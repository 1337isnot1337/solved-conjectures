"""Small regression test for the entire vector of first differences."""

from pathlib import Path
from random import Random
from runpy import run_path
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Keep assertions enabled")

HERE = Path(__file__).resolve().parent
direct = run_path(str(HERE / "hook_audit.py"))["direct"]

# Call expand unchanged and print all words, including high words equal to zero.
DRIVER = r"""
#define main audit_main
#include "hook_audit.cpp"
#undef main
#include <cinttypes>

template<int W> void dump(int n, const Shape& shape) {
    std::vector<Residue<W>> values;
    Counts out;
    expand<W>(n, shape, values, out);
    for (auto elem : values) {
        for (int j = W-1; j >= 0; --j) std::printf("%016" PRIx64, elem[j]);
        std::putchar(' ');
    }
    std::putchar('\n');
}

int main() {
    smoke<4>();
    smoke<6>();
    int n, w, rows;
    while (std::scanf("%d%d%d", &n, &w, &rows) == 3) {
        Shape shape(rows);
        for (int& t : shape) assert(std::scanf("%d", &t) == 1);
        if (w == 4) dump<4>(n, shape);
        else dump<6>(n, shape);
    }
}
"""


def samples():
    rng = Random(6202697)

    def part(n):
        a = []
        while n:
            x = rng.randint(1, min(a[-1] if a else n, n))
            a.append(x)
            n -= x
        return tuple(a)

    for _ in range(500):
        yield part(rng.randint(1, 80)), 4
    for _ in range(100):
        n = rng.randint(28, 80)
        cuts = sorted(rng.random() for _ in range(rng.randint(2, 12)))
        b = [0] + [int(t*n) for t in cuts] + [n]
        yield tuple(sorted((v-u for u, v in zip(b, b[1:]) if u < v), reverse=True)), 4
    for a in [(8, 7, 7, 7, 6, 6, 5, 4), (15, 12, 11, 9, 9, 8, 8, 5, 3),
              (10,)*8, (5,)*16, (11, 10, 10, 9, 9, 7, 6, 6, 6, 3, 3)]:
        for w in (4, 6):
            yield a, w
    for n, m in [(599, 6), (599, 5), (299, 26), (299, 7), (250, 24), (81, 20)]:
        for _ in range(4):
            yield (n-m,) + part(m), 4
    for a in [(41, 40), (51, 30), (100, 95, 1, 1), (169, 169), (168, 167, 4),
              (180, 155, 2, 1, 1), (169, 166, 1, 1, 1, 1)]:
        yield a, 6


def check(work):
    cases = list(samples())
    inputs = "".join(f"{sum(a)} {w} {len(a)} " + " ".join(map(str, a)) + "\n"
                     for a, w in cases)
    expected = []
    for a, w in cases:
        v = direct(a)
        assert max(map(abs, v)) < 1 << (64*w-1)
        expected.append([x % (1 << (64*w)) for x in v])
    print(len(cases), "cases,", sum(map(len, expected)), "entries per build", flush=True)
    source = work / "dump.cpp"
    source.write_text(DRIVER)
    binary = work / "sample"
    for extra in [["-O2"], ["-O3"], ["-O1", "-D_GLIBCXX_ASSERTIONS",
                                     "-fsanitize=undefined", "-fno-sanitize-recover=all"]]:
        run(["g++", "-std=c++17", "-fopenmp", "-Wall", "-Wextra", "-Werror",
             *extra, "-I", HERE, source, "-o", binary], check=True)
        lines = run([binary], input=inputs, text=True, stdout=PIPE, check=True).stdout.splitlines()
        assert len(lines) == len(expected)
        for (a, w), line, want in zip(cases, lines, expected):
            assert [int(x, 16) for x in line.split()] == want, (a, w, extra)
        print("passed", *extra, flush=True)


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        check(Path(directory))
