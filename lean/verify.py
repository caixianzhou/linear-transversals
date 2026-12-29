"""Run via lake env python3 verify.py --replay after installing the pinned dependencies."""
import argparse
import concurrent.futures
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
PIN = "leanprover/lean4:v4.35.0"
EXPECTED = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = {
    'Pouzet.SA.annihilator_at',
    'Pouzet.SA.annihilator',
    'Pouzet.SA.link_mul_minimal',
    'Pouzet.SA.link_pow',
    'Pouzet.SA.link_mul',
    'Pouzet.Lower.mem_row',
    'Pouzet.Lower.card_row',
    'Pouzet.Lower.w_ne',
    'Pouzet.Lower.w_cancel',
    'Pouzet.Lower.sum_weight',
    'Pouzet.Lower.f_ne',
    'Pouzet.Lower.g_row',
    'Pouzet.Lower.pure_f',
    'Pouzet.Lower.pure_g',
    'Pouzet.Lower.section_f',
    'Pouzet.Lower.f_nonzero',
    'Pouzet.Lower.g_nonzero',
    'Pouzet.Lower.row_full',
    'Pouzet.Lower.row_many',
    'Pouzet.Lower.size_cover',
    'Pouzet.Lower.product_local',
    'Pouzet.Lower.product_zero',
    'Pouzet.Lower.attain',
    'Pouzet.pouzetLower',
    'Pouzet.SA.clip_extends',
    'Pouzet.SA.clip_join',
    'Pouzet.SA.pureCut',
    'Pouzet.SA.at_empty',
    'Pouzet.SA.posdeg',
    'Pouzet.root_closure',
    'Pouzet.Scale.mem_fiber',
    'Pouzet.Scale.mem_assemble',
    'Pouzet.Scale.assemble_fiber',
    'Pouzet.Scale.fiber_assemble',
    'Pouzet.Scale.fiber_sdiff',
    'Pouzet.Scale.card_assemble',
    'Pouzet.Scale.card_fiber',
    'Pouzet.Scale.power_factor',
    'Pouzet.Scale.q_nonzero',
    'Pouzet.Scale.q_square_zero',
    'Pouzet.Scale.atom_prod',
    'Pouzet.Scale.ker_prod',
    'Pouzet.Scale.subst_prod',
    'Pouzet.Scale.subst_zero',
    'Pouzet.Scale.Pattern.unique',
    'Pouzet.Scale.Pattern.card',
    'Pouzet.Scale.ker_ne_iff',
    'Pouzet.Scale.subst_nonzero',
    'Pouzet.Scale.subst_pure',
    'Pouzet.Scale.subst_ne_zero',
    'Pouzet.Scale.cost',
    'Pouzet.Scale.misses',
    'Pouzet.Scale.covers_in',
    'Pouzet.Scale.covers_out',
    'Pouzet.SA.mul_comm',
    'Pouzet.SA.mul_assoc',
    'Pouzet.SA.zero_mul',
    'Pouzet.SA.mul_zero',
    'Pouzet.SA.pow_zero_mul',
    'Pouzet.SA.pow_one',
    'Pouzet.SA.pow_add',
    'Pouzet.SA.clip_mul',
    'Pouzet.SA.clip_pow',
    'Pouzet.SA.pure_mul',
    'Pouzet.SA.pure_pow',
    'Pouzet.SA.pure_deriv',
    'Pouzet.SA.mul_sum',
    'Pouzet.SA.combineLinks',
    'Pouzet.SA.minimalForF',
    'Pouzet.SA.completionLink',
    'Pouzet.SA.completeCover',
    'Pouzet.SA.jointClip',
    'Pouzet.SA.coverOfClip',
    'Pouzet.SA.fixedDegree',
    'Pouzet.generic_combination',
    'Pouzet.generic_annihilator',
    'Pouzet.SA.linearTail',
    'Pouzet.SA.packing',
    'Pouzet.SA.hitCount',
    'Pouzet.SA.insideCount',
    'Pouzet.SA.coverFromMatching',
    'Pouzet.uniformLinear',
    'Pouzet.uniformExists',
    'Pouzet.leastNat',
    'Pouzet.tauSymm',
    'Pouzet.linearGeneral',
    'Pouzet.linearQuadratic',
    'Pouzet.linearOrder',
    'Pouzet.factors',
    'Pouzet.degreeOne',
    'Pouzet.atLeastTwice',
    'Pouzet.linearTheta',
    'Pouzet.quadUpper',
    'Pouzet.exactQuadratic',
    'Pouzet.SA.linearNilMatching',
    'Pouzet.SA.outsideCount',
    'Pouzet.SA.quadOff',
    'Pouzet.SA.quadTopCover',
    'Pouzet.SA.quadFirstFive',
    'Pouzet.SA.sixBound',
    'Pouzet.SA.linearCoeff',
    'Pouzet.Scale.subst_pow',
    'Pouzet.Scale.onesPure',
    'Pouzet.Scale.blocksTop',
    'Pouzet.Scale.blocksSupport',
    'Pouzet.Scale.blocksEdge',
    'Pouzet.Scale.blocksSharp',
    'Pouzet.quadSharp',
    'Pouzet.SA.topPower',
    'Pouzet.SA.markOutside',
}
DENY = re.compile(r"\b(?:axiom|sorry|admit|sorryAx|native_decide|unsafe|implemented_by|extern|ofReduceBool)\b")
IMPORTS = re.compile(r"^(?:public )?import ((?:Pouzet|Transversal)[.A-Za-z0-9]*)", re.M)
AXIOMS = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")

def run():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--jobs", type=int, default=2)
    args.add_argument("--replay", action="store_true")
    opts = args.parse_args()
    if not os.environ.get("LEAN_PATH"):
        raise RuntimeError("Use lake env python3 verify.py in the project directory.")
    if (ROOT / "lean-toolchain").read_text().strip() != PIN:
        raise RuntimeError("Unexpected toolchain")
    ver = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True)
    print(ver.rstrip(), flush=True)
    if "version 4.35.0," not in ver:
        raise RuntimeError("Lean version differs from the pinned version")
    if DENY.search((ROOT / "verification/Audit.lean").read_text()):
        raise ValueError("Unexpected token in audit interface")
    mods = {}
    def visit(name):
        if name in mods:
            return
        rel = Path(*name.split(".")).with_suffix(".lean")
        text = (ROOT/rel).read_text(encoding="utf8")
        if DENY.search(text):
            raise ValueError(f"Disallowed source token in {name}")
        children = set(IMPORTS.findall(text))
        mods[name] = (rel, children)
        for child in children:
            visit(child)
    visit("Transversal")
    on_disk = set(ROOT.glob("*.lean")) | set((ROOT / "Transversal").rglob("*.lean")) | set((ROOT / "Pouzet").rglob("*.lean"))
    if on_disk != {ROOT/v[0] for v in mods.values()}:
        raise ValueError("Unexpected Lean sources outside the import graph")
    with tempfile.TemporaryDirectory(prefix="pouzet-") as tmp:
        out = Path(tmp)
        deps = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep)
                if p and Path(p).resolve() not in (ROOT, (ROOT/".lake/build/lib/lean").resolve())]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *deps]))
        def build(name):
            path = mods[name][0]
            dest = out / path.with_suffix(".olean")
            dest.parent.mkdir(exist_ok=True, parents=True)
            task = subprocess.run(["lean", "-DwarningAsError=true", "-j", "3",
                                   "-o", str(dest), str(path)], text=True,
                                  env=env, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if task.returncode:
                raise RuntimeError(task.stdout)
            hits = AXIOMS.findall(task.stdout)
            for decl, ax in hits:
                if set(re.split(r",\s*", ax.strip())) - EXPECTED:
                    raise ValueError(f"{decl} depends on {ax}")
            hits += [(name, "none") for name in
                     re.findall(r"'([^']+)' does not depend on any axioms", task.stdout)]
            return hits
        todo, pending, done, checks = set(mods), {}, set(), {}
        with concurrent.futures.ThreadPoolExecutor(max_workers=opts.jobs) as pool:
            while todo or pending:
                for name in sorted(todo):
                    if mods[name][1] <= done:
                        pending[pool.submit(build, name)] = name
                        todo.remove(name)
                if not pending:
                    raise RuntimeError("Unresolvable import graph")
                finished, _ = concurrent.futures.wait(pending, return_when=concurrent.futures.FIRST_COMPLETED)
                for job in finished:
                    name = pending.pop(job)
                    checks.update(job.result())
                    done.add(name)
                    print(f"Checked {name}", flush=True)
        if set(checks) != TARGETS:
            raise ValueError(f"Axiom report mismatch: {TARGETS.symmetric_difference(checks)}")
        for name in sorted(TARGETS):
            print(name, checks[name])
        print(f"Passed {len(done)} modules and {len(checks)} distinct axiom reports.", flush=True)
        subprocess.run(["lean", "-DwarningAsError=true", "verification/Audit.lean"],
                       cwd=ROOT, env=env, check=True)
        if opts.replay:
            env.setdefault("LEAN_NUM_THREADS", "2")
            result = subprocess.run(["leanchecker", "-v", "Pouzet", "Transversal"], cwd=ROOT,
                                    env=env, check=True, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(result.stdout, end="")
            replayed = re.findall(r"^replaying ((?:Pouzet|Transversal)[.A-Za-z0-9]*)$", result.stdout, re.M)
            if sorted(replayed) != sorted(mods):
                raise RuntimeError("Kernel replay coverage mismatch")
            print(f"Project kernel replay passed for all {len(replayed)} modules.")
if __name__ == "__main__":
    run()
