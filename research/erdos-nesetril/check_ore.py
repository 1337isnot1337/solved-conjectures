"""Reproduce the 24-color local enumeration in ORE.md using C++20."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


SOURCE = "d022246de158b7675d0f5d792e75ac363a89ceb057042cd8b271c7540e838efa"


def make_source(path):
    original = path.read_bytes()
    if sha256(original).hexdigest() != SOURCE:
        raise ValueError("unexpected enumerate_31.cpp")
    text = original.decode()
    roles = Path(__file__).with_name("ore_roles.hpp").read_text()
    for before, after, count in (
        ("int sum = 5 * std::popcount", "int sum = 4 * std::popcount", 1),
        ("17 + 3 * loss", "14 + 3 * loss", 1),
        ("> 9", "> 7", 2),
        ("<= 9", "<= 7", 2),
        ("if (m >= largest)", "if (m <= 9 && m >= largest)", 1),
        ("struct Extension {", roles + "\nstruct Extension {", 1),
        ("++outputs;", "++outputs;\n        if (!Roles{}.test(g, red)) return;", 1),
        ('std::puts("");', 'std::puts("");\n        std::exit(1);', 1),
        ("int main() {", "int main() {\n    test_roles();", 1),
    ):
        if text.count(before) != count:
            raise ValueError(f"unexpected source near {before!r}")
        text = text.replace(before, after)
    return text


def run(source):
    with TemporaryDirectory() as name:
        work = Path(name)
        cpp, exe = work / "enumerate.cpp", work / "enumerate"
        cpp.write_text(make_source(source))
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++20", "-O3",
                        "-march=native", "-Wall", "-Wextra", "-Wpedantic",
                        "-Werror", str(cpp), "-o", str(exe)], check=True)
        result = subprocess.run([str(exe)], check=True, stderr=subprocess.PIPE, text=True)
        print(result.stderr, end="")
        if not result.stderr.strip().endswith("output records 572972"):
            raise ValueError("unexpected number of models")
        print("No surviving assignment.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path,
                        default=Path(__file__).with_name("enumerate_31.cpp"))
    run(parser.parse_args().source)
