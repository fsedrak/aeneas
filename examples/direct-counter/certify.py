"""Run with lake env python3 -B from backends/lean. Accept a standalone counter crate."""
import os
from pathlib import Path
import sys
import tempfile
from check import extract, certify

if __name__ == "__main__":
    source, = sys.argv[1:]
    os.environ["AENEAS_NATIVE"] = "1"
    with tempfile.TemporaryDirectory() as directory:
        extract(Path(directory), Path(source).read_text())
        certify(Path(directory))
    print("Lean validated the counter translation and exceptional trace plan.")
