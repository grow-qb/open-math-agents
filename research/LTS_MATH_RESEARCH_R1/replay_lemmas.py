"""Replay campaign lemmas in an already prepared, pinned formal-conjectures checkout."""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile

FC_REV = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MODULES = {
    "DivisorArcs": ("Erdos142DivisorArcs.inArc_multiple",
                    "Erdos142DivisorArcs.outside_covered_arcs"),
    "RoughCofactors": ("Erdos142RoughCofactors.collision",
                       "Erdos142RoughCofactors.card_le_of_cover"),
    "FejerGrid": ("FejerGrid.energy", "FejerGrid.kernel_sum", "FejerGrid.centered_bound"),
    "SpectralMass": ("Erdos142SpectralMass.weighted_cubic",),
    "AffineCells": ("Erdos142AffineCells.label_midpoint",
                    "Erdos142AffineCells.labels_constant"),
}


def output(args, cwd):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def check_report(log, names):
    for name in names:
        prefix = re.escape("'" + name + "'")
        if re.search(prefix+r" does not depend on any axioms", log):
            print(name, "[]")
            continue
        found = re.search(prefix+r" depends on axioms: \[([^\]]*)\]", log)
        if found is None:
            raise ValueError("Missing axiom report for "+name)
        axioms = {part.strip() for part in found[1].split(",") if part.strip()}
        if axioms-ALLOWED:
            raise ValueError("Unexpected axioms for "+name+": "+str(sorted(axioms-ALLOWED)))
        print(name, sorted(axioms))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("--module", choices=MODULES, action="append")
    opts = parser.parse_args()
    fc = opts.checkout.resolve()
    if output(["git","rev-parse","HEAD"],fc) != FC_REV:
        raise SystemExit("Different formal-conjectures revision")
    if output(["git","rev-parse","HEAD"],fc/".lake/packages/mathlib") != MATHLIB_REV:
        raise SystemExit("Different Mathlib revision")
    version = output(["lake","env","lean","--version"],fc)
    if not re.search(r"\bversion 4\.33\.1\b",version):
        raise SystemExit("Unexpected compiler: "+version)
    print(version)
    root = Path(__file__).resolve().parent
    for mod in opts.module or MODULES:
        names = MODULES[mod]
        source = (root/(mod+".lean")).read_text()
        with tempfile.TemporaryDirectory(prefix="lts-lean-") as tmp:
            entry = Path(tmp)/(mod+".lean")
            entry.write_text(source+"\n"+"\n".join("#print axioms "+n for n in names)+"\n")
            run = subprocess.run(["lake","env","lean",str(entry)],cwd=fc,text=True,
                                 stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=1800)
            print(run.stdout,end="")
            if run.returncode:
                raise SystemExit(run.returncode)
            check_report(run.stdout,names)


if __name__=="__main__":
    main()
