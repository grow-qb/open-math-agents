"""Recheck the weighted local count against the campaign's pinned Mathlib."""
import argparse
from pathlib import Path
import os
import re
import subprocess
import tempfile

MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MODULES = {
    "LocalFrameNat": ("Erdos142LocalNat", ("weightedCount_le", "model_lower", "local_deficit")),
    "LocalCyclic": ("Erdos142LocalNat", ("cyclicCount_eq", "cyclic_local_deficit", "total_height")),
    "LocalNormalized": ("Erdos142LocalNat", ("normalized_local_deficit", "normalized_local_alternative")),
    "AffineFrameTransfer": ("Erdos142Frames", ("validCenter_iff", "centerAt_injective",
                                               "affine_progression", "step_bound", "lift_ambient_frame")),
    "WindowEdges": ("Erdos142LocalNat", ("edge_count", "stable_interval")),
}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path, help="prepared Mathlib git checkout")
    args = parser.parse_args()
    root = args.mathlib.resolve()
    sources = Path(__file__).resolve().parent
    def output(command, env=None):
        return subprocess.check_output(command, cwd=root, env=env, text=True)
    if output(["git", "rev-parse", "HEAD"]).strip() != MATHLIB:
        raise SystemExit("Unexpected Mathlib revision")
    if LEAN not in output(["lake", "env", "lean", "--version"]):
        raise SystemExit("Unexpected Lean compiler")
    # Lake supplies the same module search path that it uses for this checkout.
    imports = output(["lake", "env", "printenv", "LEAN_PATH"]).strip().split(os.pathsep)
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, *imports]))
        for module, (namespace, names) in MODULES.items():
            subprocess.run(["lean", f"--root={sources}", "-o", str(Path(tmp, module+".olean")),
                            str(sources/(module+".lean"))], cwd=root, env=env, check=True)
            subprocess.run(["leanchecker", "-v", module], cwd=root, env=env, check=True)
            full_names = [f"{namespace}.{name}" for name in names]
            audit = Path(tmp, "Audit.lean")
            audit.write_text(f"import {module}\n"+"".join(f"#print axioms {name}\n" for name in full_names))
            report = output(["lean", str(audit)], env=env)
            for name in full_names:
                if f"'{name}' does not depend on any axioms" in report:
                    continue
                match = re.search(r"'"+re.escape(name)+r"' depends on axioms: \[(.*?)\]", report, re.S)
                if not match or set(x.strip() for x in match[1].split(","))-ALLOWED:
                    raise SystemExit(f"Missing or unexpected axiom list for {name}")
            print(report, end="")

if __name__ == "__main__":
    main()
