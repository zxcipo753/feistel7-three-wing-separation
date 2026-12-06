"""Rebuild all results in a temporary directory and compare them with the release."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import csv
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True
from prepare import build
from run_regression import replay

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SAVED = ROOT / "results"


def check_lean(work, output, env):
    source = ROOT / "lean"
    installed = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
    lean = env.get("LEAN") or (str(installed) if installed.is_file() else shutil.which("lean"))
    if not lean:
        raise RuntimeError("Lean 4.36.0 is required. Set LEAN to its executable.")
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, text=True).strip()
    if "version 4.36.0," not in version:
        raise RuntimeError(version)
    env = dict(env, LEAN_PATH=str(work))
    for name in ("AdaptiveCounting", "Footprints", "MiddleCells", "RoundEight"):
        path = source / (name + ".lean")
        body = path.read_text()
        if re.search(r"\b(sorry|admit|axiom)\b", body):
            raise ValueError("Unexpected proof placeholder or axiom in " + path.name)
        run = subprocess.run([lean, "-j1", "-t0", "-DwarningAsError=true", "-R", source,
                              "-o", work / (name + ".olean"), path],
                             cwd=ROOT, env=env, check=True, stdout=subprocess.PIPE, text=True)
    names = re.findall(r"^#print axioms (\S+)$", body, re.MULTILINE)
    theorems = re.findall(r"^theorem (\w+)", body, re.MULTILINE)
    assert names == ["Feistel.Transcripts." + t for t in theorems] and len(names) == 56
    assert run.stdout.splitlines() == ["'" + t + "' does not depend on any axioms" for t in names]
    (output / "lean.txt").write_text(run.stdout)
    print("Lean 4.36.0 checked all 56 named theorems without axioms.", flush=True)


def grid_sample(program, work, output, env):
    for name in ("regression.csv", "regression-cases.csv"):
        shutil.copyfile(SAVED / name, output / name)
    sample = work / "grid-sample.csv"
    subprocess.run([program, "8", "810000", "interleaved", "256", sample],
                   env=env, check=True, stdout=subprocess.DEVNULL)
    with (output / "regression-cases.csv").open() as handle:
        rows = [row for row in csv.DictReader(handle) if row["bits"] == "8" and row["first"] == "810000"
                and row["mode"] == "interleaved" and 810000 <= int(row["trial"]) < 810256]
    fields = ("bits", "first", "mode", "trial", "old", "new")
    assert sample.read_text() == "".join(",".join(r[k] for k in fields) + "\n" for r in rows)


def check_receipts(output):
    receipt = json.loads((SAVED / "verification.json").read_text())
    def table(name):
        with (output / name).open() as handle:
            return list(csv.DictReader(handle))

    exterior = table("exterior.csv")
    canonical = table("canonical.csv")
    grid = table("regression.csv")
    assert len(exterior) == 48 and all(int(r["completion_attempts"]) == 0 and
                                      int(r["received_demands"]) > 0 for r in exterior)
    assert len(canonical) == 7 and all(int(r["real_draws"]) == 20000 and
               int(r["clean_extensions"]) <= int(r["regular"]) <= 20000 and
               r["clean_extensions"] == r["eager_replays"] == r["before_inner_replays"] for r in canonical)
    assert len(grid) == 12 and sum(int(r["trials"]) for r in grid) == receipt["grid_trials"] == 120000
    assert len((output / "lean.txt").read_text().splitlines()) == receipt["axiom_free_declarations"] == 56
    assert sum(int(r["round_calls"]) for r in exterior) == receipt["exterior_lazy_law_returns"] == 786432
    assert sum(int(r["real_draws"]) for r in canonical) == receipt["real_cylinder_draws"] == 140000
    assert sum(int(r["clean_extensions"]) for r in canonical) == receipt["clean_cylinders_per_policy"] == 106141
    hashes = receipt["result_sha256"]
    assert set(hashes) == {f.name for f in output.iterdir()}
    for name, digest in hashes.items():
        for path in (SAVED / name, output / name):
            if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
                raise ValueError("Receipt mismatch in " + name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reuse-grid", action="store_true",
                        help="recheck the archived masks and replay a 256-seed sample instead of the full grid")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Use Python without optimization so verification assertions are enabled.")
    with TemporaryDirectory(prefix="feistel-verification-") as tmp:
        work = Path(tmp)
        output = work / "results"
        output.mkdir()
        env = dict(os.environ, FEISTEL_RESULTS=str(output), PYTHONDONTWRITEBYTECODE="1")
        check_lean(work, output, env)
        build(work)
        for fixture in ([], ["inner"]):
            print("Replaying targeted cohorts", *fixture, flush=True)
            subprocess.run([work / "archive", *fixture], cwd=work, env=env, check=True)
        for binary, name in (("exterior", "exterior"), ("canonical", "canonical"), ("fiber_census", "fiber-census")):
            print("Checking", name, flush=True)
            with (output / (name + ".csv")).open("w") as handle:
                subprocess.run([work / binary], cwd=work, env=env, check=True, stdout=handle)
        subprocess.run([sys.executable, "-B", HERE / "exact.py"], cwd=work, env=env, check=True)
        if args.reuse_grid:
            grid_sample(work / "regression", work, output, env)
        else:
            replay(work / "regression", output)
        subprocess.run([sys.executable, "-B", HERE / "audit.py"], cwd=work, env=env, check=True)
        check_receipts(output)
    print("All receipts match. Grid replayed:", 256 if args.reuse_grid else 120000, flush=True)


if __name__ == "__main__":
    main()
