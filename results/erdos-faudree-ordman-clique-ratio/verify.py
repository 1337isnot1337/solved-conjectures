#!/usr/bin/env python3
"""Run all finite checks used for the sharp clique-partition ratio."""
from pathlib import Path
import subprocess
import sys


def check(script, *args):
    print(f"Checking {script}", flush=True)
    subprocess.run([sys.executable, Path(__file__).with_name(script), *args], check=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    check("verify_rectangles.py")
    check("verify_star.py")
    check("verify_triangle_free.py", "--cddexec", "cddexec_gmp")
    check("packing.py")
    check("slope.py")
    check("six.py")
    check("four_gram.py")
    check("four_star.py")
    check("four_square.py")
    check("five_star.py")
    check("five.py")
    check("bernstein_psd.py", "--q", "3", "--L", "5", "--target", "3/56")
