#!/usr/bin/env python3
"""check_selfhosted_fork_guard.py — no fork PR reaches a self-hosted runner.

Every job in .github/workflows/ whose runs-on names `self-hosted` must use
exactly the fail-closed form

  ${{ (github.event_name == 'push' || (github.event_name == 'pull_request' && github.event.pull_request.head.repo.full_name == github.repository)) && fromJSON('[...]') || 'ubuntu-24.04' }}

so the self-hosted labels are chosen only for an allowlist of trusted
events: a push, or a PR whose head repository is this one. Every other event
(merge_group, schedule, workflow_dispatch, a fork PR, a deleted fork whose
head.repo is null) falls to the hosted runner. Rejected:
  - the earlier denylist form `event_name != 'pull_request' || <same-repo>`,
    which chose self-hosted for every event that is not pull_request;
  - a plain self-hosted label (list or string);
  - the fail-open form `head.repo.fork && 'ubuntu-latest' || [...]`, which
    picks self-hosted whenever .fork is not true, including a null head.repo;
  - any self-hosted job in a workflow with a trigger outside TRUSTED. The
    allowlist form already sends such triggers to the hosted runner; this
    stays as a second layer against a later edit of the form
    (pull_request_target, workflow_run, issue_comment, pull_request_review*);
  - no self-hosted job at all, so the check never passes having compared
    nothing (delete it if ordeal stops using self-hosted runners);
  - a floating `ubuntu-latest` anywhere a job's runner is chosen (plain,
    matrix value, the fail-closed fallback). The label moves to a new Ubuntu
    release without a commit here, changing apt packages, Python and the
    preinstalled tools under every hosted job; moving to a newer image is a
    deliberate PR that names the version.
"""
import pathlib
import re
import sys

import yaml

FORM = re.compile(
    r"^\$\{\{ \(github\.event_name == 'push' \|\| \(github\.event_name == 'pull_request' && "
    r"github\.event\.pull_request\.head\.repo\.full_name == github\.repository\)\) && "
    r"fromJSON\('\[[^\]]*\"self-hosted\"[^\]]*\]'\) \|\| 'ubuntu-\d+\.\d+' \}\}$"
)
MATRIX_REF = re.compile(r"^\$\{\{\s*(fromJSON\()?matrix\.([A-Za-z0-9_-]+)\)?\s*\}\}$")
# Triggers only a maintainer or this repository's own branches can cause,
# plus pull_request, which the expression itself sends to a hosted runner
# unless the head repository is this one.
TRUSTED = {"push", "pull_request", "schedule", "workflow_dispatch", "merge_group"}


def _strings(node, path=()):
    """Yield (path, text) for every string scalar, skipping job steps."""
    if isinstance(node, dict):
        for k, v in node.items():
            if len(path) == 2 and path[0] == "jobs" and k == "steps":
                continue  # steps cannot pick the runner; outputs are caught below
            yield from _strings(v, path + (k,))
    elif isinstance(node, list):
        for i, v in enumerate(node):
            yield from _strings(v, path + (i,))
    elif isinstance(node, str):
        yield path, node


HOSTED = re.compile(r"^(ubuntu-\d+\.\d+(-arm)?|(macos|windows)-[A-Za-z0-9._-]+)$")
FLOATING = "ubuntu-latest"
FLOAT_MSG = "floating ubuntu-latest: pin the image version (ubuntu-24.04); a move is its own PR"


def _runner_problem(spec):
    """None if the job's runs-on is on the allowlist, else the reason.
    Allowlist: a GitHub-hosted image name, the fail-closed form, or a plain
    matrix.* reference whose every literal value is a hosted image. Labels
    alone select self-hosted runners (`[linux, light]`, a bare `light`, a
    `group:` map), so everything else fails, with or without the word
    self-hosted."""
    ro = spec.get("runs-on")
    if FLOATING in str(ro) or FLOATING in str((spec.get("strategy") or {}).get("matrix")):
        return FLOAT_MSG
    if isinstance(ro, str):
        t = ro.strip()
        if HOSTED.match(t) or FORM.match(t):
            return None
        m = MATRIX_REF.match(t)
        if m:
            matrix = (spec.get("strategy") or {}).get("matrix")
            key = m.group(2)
            if not isinstance(matrix, dict):
                return f"runs-on is matrix.{key}, but the matrix is not a literal map"
            vals = list(matrix.get(key) or []) if isinstance(matrix.get(key) or [], list) else [None]
            vals += [inc[key] for inc in (matrix.get("include") or []) if isinstance(inc, dict) and key in inc]
            odd = [v for v in vals if not (isinstance(v, str) and HOSTED.match(v))]
            if not vals or odd:
                return f"matrix.{key} has a value that is not a hosted image: {odd or 'none listed'}"
            return None
        if "${{" in t:
            return "runs-on is computed at run time; only the fail-closed form or matrix.* is checkable"
        return f"runs-on label {t!r} is not a hosted image (a custom label can select a self-hosted runner)"
    return f"runs-on is a {type(ro).__name__} (label list or group map), which can select a self-hosted pool"


def check(wfdir):
    """Return (seen, bad): seen lists the jobs that run on the self-hosted
    pool through the fail-closed form; bad maps each failing job or string to
    its reason. Two layers: every job's runs-on must be on the allowlist
    (_runner_problem), and every string mentioning self-hosted outside job
    steps must be a job's own runs-on in the fail-closed form, so a label in
    a matrix, an input default or env fails. (A label in a repository
    variable, `vars.X`, is invisible to a file check; such a runs-on is a
    run-time expression and fails the first layer.)"""
    bad, seen = {}, []
    for wf in sorted([*wfdir.glob("*.yml"), *wfdir.glob("*.yaml")]):
        doc = yaml.safe_load(wf.read_text()) or {}
        on = doc.get(True, doc.get("on")) or {}
        events = set(on) if isinstance(on, (dict, list)) else {on}
        untrusted = sorted(str(e) for e in events - TRUSTED)
        jobs = doc.get("jobs") or {}
        for job, spec in jobs.items():
            if "runs-on" not in spec:
                continue  # a reusable-workflow call; its jobs are checked in their own file
            where = f"{wf.name}:{job}"
            problem = _runner_problem(spec)
            if problem:
                bad[where] = problem
            elif FORM.match(str(spec["runs-on"]).strip()):
                seen.append(where)
                if untrusted:
                    bad[where] = f"workflow trigger(s) outside the allowlist: {', '.join(untrusted)}"
        rest = {k: v for k, v in doc.items() if k is not True and k != "on"} | {"on": on}
        for path, text in _strings(rest):
            if "self-hosted" not in text:
                continue
            if len(path) >= 3 and path[0] == "jobs" and path[2] == "runs-on" and FORM.match(text.strip()):
                continue
            bad[f"{wf.name}:{'.'.join(map(str, path))}"] = (
                "self-hosted label outside a job's fail-closed runs-on (matrix, input, env, ...)")
    return seen, bad


GOOD = ("${{ (github.event_name == 'push' || (github.event_name == 'pull_request' && "
        "github.event.pull_request.head.repo.full_name == github.repository)) && "
        "fromJSON('[\"self-hosted\",\"linux\",\"x64\",\"light\"]') || 'ubuntu-24.04' }}")
DENYLIST = ("${{ (github.event_name != 'pull_request' || "
            "github.event.pull_request.head.repo.full_name == github.repository) && "
            "fromJSON('[\"self-hosted\",\"linux\",\"x64\",\"light\"]') || 'ubuntu-24.04' }}")
FAIL_OPEN = ("${{ github.event.pull_request.head.repo.fork && 'ubuntu-24.04' || "
             "fromJSON('[\"self-hosted\",\"linux\",\"x64\",\"light\"]') }}")


def self_test():
    """Each rule in both directions over planted workflows: a rule seen only
    to pass is indistinguishable from one that cannot fail."""
    import tempfile

    def wf(on, runs_on):
        return yaml.safe_dump({"on": on, "jobs": {"a": {"runs-on": runs_on, "steps": []}}})

    cases = [
        # (name, filename, workflow text, expect failure)
        ("good form, every trusted trigger -> holds", "x.yml",
         wf(["push", "pull_request", "schedule", "workflow_dispatch", "merge_group"], GOOD), False),
        ("good form in a .yaml file -> holds", "x.yaml", wf(["push"], GOOD), False),
        ("plain label list -> fails", "x.yml", wf(["push"], ["self-hosted", "linux", "x64", "light"]), True),
        ("plain label string -> fails", "x.yml", wf(["push"], "self-hosted"), True),
        ("fail-open fork form -> fails", "x.yml", wf(["push", "pull_request"], FAIL_OPEN), True),
        ("earlier denylist form -> fails", "x.yml",
         wf(["push", "pull_request", "merge_group"], DENYLIST), True),
        ("unguarded job in a .yaml file -> fails", "x.yaml", wf(["push"], ["self-hosted"]), True),
        ("no self-hosted job -> fails", "x.yml", wf(["push"], "ubuntu-24.04"), True),
        ("self-hosted runner from strategy.matrix -> fails", "x.yml", yaml.safe_dump({
            "on": ["push", "pull_request"],
            "jobs": {"a": {"strategy": {"matrix": {"runner": ['["self-hosted","linux"]', '"ubuntu-24.04"']}},
                           "runs-on": "${{ fromJSON(matrix.runner) }}", "steps": []}}}), True),
        ("self-hosted label in an input default -> fails", "x.yml", yaml.safe_dump({
            "on": {"workflow_dispatch": {"inputs": {"r": {"default": "self-hosted"}}}},
            "jobs": {"a": {"runs-on": "${{ inputs.r }}", "steps": []}}}), True),
        ("custom label list without the word -> fails", "x.yml", yaml.safe_dump({
            "on": ["push"], "jobs": {"a": {"runs-on": ["linux", "light"], "steps": []},
                                     "b": {"runs-on": GOOD, "steps": []}}}), True),
        ("bare custom label -> fails", "x.yml", yaml.safe_dump({
            "on": ["push"], "jobs": {"a": {"runs-on": "light", "steps": []},
                                     "b": {"runs-on": GOOD, "steps": []}}}), True),
        ("runner group map -> fails", "x.yml", yaml.safe_dump({
            "on": ["push"], "jobs": {"a": {"runs-on": {"group": "ordeal-pool"}, "steps": []},
                                     "b": {"runs-on": GOOD, "steps": []}}}), True),
        ("matrix value that is a custom label -> fails", "x.yml", yaml.safe_dump({
            "on": ["push"], "jobs": {"m": {"strategy": {"matrix": {"include": [{"os": "ubuntu-24.04"}, {"os": "light"}]}},
                                           "runs-on": "${{ matrix.os }}", "steps": []},
                                     "b": {"runs-on": GOOD, "steps": []}}}), True),
        ("contains() matrix guard with a [linux, light] runner -> fails", "x.yml", yaml.safe_dump({
            "on": ["push", "pull_request"],
            "jobs": {"m": {"strategy": {"matrix": {"runner": ['["linux","light"]', '"ubuntu-24.04"']}},
                           "runs-on": "${{ (github.event_name != 'pull_request' || "
                                      "github.event.pull_request.head.repo.full_name == github.repository || "
                                      "!contains(matrix.runner, 'self-hosted')) && fromJSON(matrix.runner) || 'ubuntu-24.04' }}",
                           "steps": []},
                     "b": {"runs-on": GOOD, "steps": []}}}), True),
        ("runner from vars -> fails", "x.yml", yaml.safe_dump({
            "on": ["push"], "jobs": {"a": {"runs-on": "${{ vars.RUNNER }}", "steps": []},
                                     "b": {"runs-on": GOOD, "steps": []}}}), True),
        ("runner from a needs output -> fails", "x.yml", yaml.safe_dump({
            "on": ["push"],
            "jobs": {"pick": {"runs-on": "ubuntu-24.04", "steps": [{"run": "echo r=x >> $GITHUB_OUTPUT"}]},
                     "a": {"needs": "pick", "runs-on": "${{ needs.pick.outputs.r }}", "steps": []},
                     "b": {"runs-on": GOOD, "steps": []}}}), True),
        ("hosted matrix runner beside a good self-hosted job -> holds", "x.yml", yaml.safe_dump({
            "on": ["push"],
            "jobs": {"m": {"strategy": {"matrix": {"os": ["ubuntu-24.04", "macos-latest"]}},
                           "runs-on": "${{ matrix.os }}", "steps": []},
                     "b": {"runs-on": GOOD, "steps": [{"name": "mentions self-hosted"}]}}}), False),
        ("self-hosted only inside a step script -> no job to check, fails as empty", "x.yml", yaml.safe_dump({
            "on": ["push"],
            "jobs": {"a": {"runs-on": "ubuntu-24.04", "steps": [{"run": "echo self-hosted"}]}}}), True),
        ("plain floating ubuntu-latest beside a good job -> fails", "x.yml", yaml.safe_dump({
            "on": ["push"], "jobs": {"a": {"runs-on": "ubuntu-latest", "steps": []},
                                     "b": {"runs-on": GOOD, "steps": []}}}), True),
        ("floating ubuntu-latest in a matrix -> fails", "x.yml", yaml.safe_dump({
            "on": ["push"], "jobs": {"m": {"strategy": {"matrix": {"os": ["ubuntu-latest", "macos-15"]}},
                                           "runs-on": "${{ matrix.os }}", "steps": []},
                                     "b": {"runs-on": GOOD, "steps": []}}}), True),
        ("floating ubuntu-latest as the fail-closed fallback -> fails", "x.yml",
         wf(["push"], GOOD.replace("ubuntu-24.04", "ubuntu-latest")), True),
        ("pinned ubuntu-24.04 job beside a good job -> holds", "x.yml", yaml.safe_dump({
            "on": ["push"], "jobs": {"a": {"runs-on": "ubuntu-24.04", "steps": []},
                                     "b": {"runs-on": GOOD, "steps": []}}}), False),
    ] + [
        (f"good form under {t} -> fails", "x.yml", wf(["push", t], GOOD), True)
        for t in ("pull_request_target", "workflow_run", "issue_comment",
                  "pull_request_review", "workflow_call")
    ]
    bad_cases = 0
    print("check_selfhosted_fork_guard self-test")
    for name, fname, text, expect_fail in cases:
        with tempfile.TemporaryDirectory() as d:
            wfdir = pathlib.Path(d)
            (wfdir / fname).write_text(text)
            seen, bad = check(wfdir)
            failed = bool(bad) or not seen
        ok = failed == expect_fail
        bad_cases += not ok
        print(f"  [{'ok  ' if ok else 'FAIL'}] {name}")
    print(f"  {len(cases) - bad_cases}/{len(cases)} cases hold")
    return 1 if bad_cases else 0


def main():
    if "--self-test" in sys.argv:
        sys.exit(self_test())
    root = pathlib.Path(__file__).resolve().parent.parent
    seen, bad = check(root / ".github" / "workflows")
    for w in seen:
        print(f"FAIL  {w}: {bad[w]}" if w in bad else f"ok    {w}")
    for w in sorted(set(bad) - set(seen)):
        print(f"FAIL  {w}: {bad[w]}")
    if not seen:
        sys.exit("FAIL  no self-hosted job found: this check compared nothing")
    if bad:
        sys.exit(f"FAIL  {len(bad)} runner problem(s): a fork PR could reach a self-hosted job, or an image floats")
    print(f"{len(seen)} self-hosted job(s), each in the fail-closed form")


if __name__ == "__main__":
    main()
