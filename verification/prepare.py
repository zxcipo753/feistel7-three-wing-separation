"""Compile the five finite verification programs, one compiler process at a time."""
from pathlib import Path
import argparse
import os
import subprocess

HERE = Path(__file__).resolve().parent
PROGRAMS = ("archive", "canonical", "exterior", "fiber_census", "regression")


def build(directory):
    directory.mkdir(parents=True, exist_ok=True)
    compiler = os.environ.get("CXX", "clang++")
    for name in PROGRAMS:
        print("Compiling", name, flush=True)
        subprocess.run([compiler, "-std=c++20", "-O2", "-Wall", "-Wextra", "-Werror",
                        "-DFEISTEL_AUDIT", "-I", HERE / "include", HERE / (name + ".cpp"),
                        "-o", directory / name], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    build(parser.parse_args().directory)
