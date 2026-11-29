"""Rebuild the research proofs and their local imports in a fresh directory."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
OFFICIAL = "FormalConjecturesForMathlib.Combinatorics.AP.Basic"
AP_HASH = "62f0a0987d49c5dbfd7b4f82a4f3dd4faba7ad545c676df06d0cda009567b5c3"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def named_axioms(module, source, directory, cwd, env):
    # Every theorem is fully qualified from its enclosing named namespaces.
    stack = []
    names = []
    for line in source.splitlines():
        start = re.fullmatch(r"namespace ([\w.]+)", line)
        end = re.fullmatch(r"end ([\w.]+)", line)
        theorem = re.match(r"theorem (\w+)", line)
        if start:
            stack.append(start[1])
        elif end and stack and stack[-1] == end[1]:
            stack.pop()
        elif theorem:
            names.append(".".join([*stack, theorem[1]]))
    driver = directory / "AuditNames.lean"
    driver.write_text(f"import {module}\n" + "".join(f"#print axioms {n}\n" for n in names))
    output = subprocess.check_output(["lean", str(driver)], cwd=cwd, env=env, text=True)
    result = {}
    for name in names:
        if f"'{name}' does not depend on any axioms" in output:
            result[name] = []
            continue
        match = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[(.*?)\]", output, re.S)
        if not match:
            raise ValueError(f"Missing audit for {name}")
        axioms = {v.strip() for v in match[1].split(",")}
        if axioms - ALLOWED:
            raise ValueError(f"{name} mentions {axioms - ALLOWED}")
        result[name] = sorted(axioms)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path)
    parser.add_argument("formal", type=Path, help="source root of pinned Formal Conjectures")
    parser.add_argument("--scratch", type=Path, help="parent of the temporary object directory")
    parser.add_argument("--evidence", type=Path, help="write hashes and per-result axiom lists")
    args = parser.parse_args()
    root = args.mathlib.resolve()
    formal = args.formal.resolve()
    new = Path(__file__).resolve().parent
    previous = new.parent / "LTS_MATH_RESEARCH_R1"
    sources = {p.stem: (new, p) for p in new.glob("*.lean")}
    roots = sorted(sources)
    for p in previous.glob("*.lean"):
        sources.setdefault(p.stem, (previous, p))
    source_ap = formal / Path(*OFFICIAL.split(".")).with_suffix(".lean")
    if hashlib.sha256(source_ap.read_bytes()).hexdigest() != AP_HASH:
        raise ValueError("Unexpected definition of arithmetic progression")
    sources[OFFICIAL] = (formal, source_ap)
    def output(cmd):
        return subprocess.check_output(cmd, cwd=root, text=True).strip()
    if output(["git", "rev-parse", "HEAD"]) != MATHLIB:
        raise ValueError("Unexpected Mathlib revision")
    if LEAN not in output(["lake", "env", "lean", "--version"]):
        raise ValueError("Unexpected Lean compiler")
    packages = output(["lake", "env", "printenv", "LEAN_PATH"])
    records = {}
    with tempfile.TemporaryDirectory(dir=args.scratch) as tmp:
        directory = Path(tmp).resolve()
        env = dict(os.environ, LEAN_PATH=str(directory) + os.pathsep + packages)
        def compile_module(module):
            if module in records:
                return
            origin, path = sources[module]
            raw = path.read_bytes()
            source = raw.decode()
            for dep in re.findall(r"^(?:public\s+)?import\s+([\w.]+)", source, re.M):
                if dep in sources:
                    compile_module(dep)
                elif dep.split(".")[0] not in {"Mathlib", "Std", "Init", "Lean"}:
                    raise ValueError(f"Unresolved import {dep} in {module}")
            target = directory / Path(*module.split(".")).with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(["lean", f"--root={origin}", "-o", str(target), str(path)],
                           cwd=root, env=env, check=True)
            subprocess.run(["leanchecker", "-v", module], cwd=root, env=env, check=True)
            record = {"sha256": hashlib.sha256(raw).hexdigest(), "leanchecker": "passed"}
            if module in roots:
                record["axioms"] = named_axioms(module, source, directory, root, env)
            records[module] = record
            print(f"Replayed {module}", flush=True)
        for module in roots:
            compile_module(module)
    evidence = {"lean_commit": LEAN, "mathlib_commit": MATHLIB, "research_modules": roots,
                "named_research_results": sum(len(v.get("axioms", {})) for v in records.values()),
                "modules": records}
    if args.evidence:
        args.evidence.write_text(json.dumps(evidence, indent=2, sort_keys=True) + "\n")
    print(f"Replayed {len(roots)} research modules and {len(records)-len(roots)} local imports.")


if __name__ == "__main__":
    main()
