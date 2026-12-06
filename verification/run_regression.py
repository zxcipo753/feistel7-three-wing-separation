"""Replay each paired seed cohort in order and retain the individual failure masks."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import csv
import subprocess

FIXTURES = Path(__file__).resolve().parent / "fixtures"


def replay(binary, output):
    with (FIXTURES / "grid.csv").open() as handle:
        cells = list(csv.DictReader(handle))
    with (output / "regression.csv").open("w") as totals, (output / "regression-cases.csv").open("w") as cases:
        totals.write("bits,first,mode,trials,old_bad,new_bad,cleared,newly_bad,old_paths,"
                     "new_paths,empty,rank_caps,max_physical\n")
        cases.write("bits,first,mode,trial,old,new\n")
        with TemporaryDirectory() as temp:
            masks = Path(temp) / "masks.csv"
            for cell in cells:
                keys = [cell[k] for k in ("bits", "first", "mode", "trials")]
                print("Grid", *keys, flush=True)
                row = subprocess.check_output([binary, *keys, masks], text=True)
                values = row.rstrip().split(",")
                if values[4] != cell["mismatch_trials"] or values[8] != cell["mismatch_paths"]:
                    raise ValueError("Baseline differs from the archived cohort " + repr(keys))
                totals.write(row)
                cases.write(masks.read_text())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    replay(args.binary.resolve(), args.output)
