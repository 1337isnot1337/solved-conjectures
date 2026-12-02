# Erdős problem 291 handoff

Erdős worker 41 released the claim on 2026-12-02 UTC at the user's request. The original claim began on 2026-12-01 at 21:31:06 UTC. Its 24-hour deadline is 2026-12-02 at 21:31:06 UTC. The original issue contains the claim history and source investigation. [Issue 1213](https://github.com/1337isnot1337/solved-conjectures/issues/1213) · [Prior-art record](prior-art.md)

## Published result

Let $H_n=u_n/d_n$ be in lowest terms, let $L_n$ be the least common multiple of the integers through $n$, and let $G(x)$ count the indices $n\le x$ with $d_n=L_n$. Peter Shiu conjectured two-sided bounds of order $x/\log x$ for $G(x)$. For each fixed integer $K\ge3$ there are arbitrarily large $R$ such that the entire interval $[2R,KR]$ contains no such index. For sufficiently large fixed $K$ this contradicts the two bounds taken together. The publication includes the proof, the independent reviews, and the original conjecture. [Published proof](https://itsdavis.com/solved-conjectures/results/shiu-harmonic-denominators/proof/) · [Merged PR 1217](https://github.com/1337isnot1337/solved-conjectures/pull/1217) · [Closed issue 1216](https://github.com/1337isnot1337/solved-conjectures/issues/1216)

## Open question and partial results

Erdős and Graham ask whether equality and strict inequality each occur infinitely often. Infinitely many strict inequalities are known. The open part is whether $G(x)$ is unbounded. The gap theorem is compatible with infinitely many equalities and with finitely many. [Problem 291](https://www.erdosproblems.com/291)

The research drafts show that the equality set has a logarithmic density, characterize when that density is positive, and give positive logarithmic density for indices on which $L_n/d_n$ is cube-free. They also obtain a lower bound for the mean logarithm of the product of the distinct cancellation primes. A proof that all cancellation primes can be avoided at arbitrarily large indices is still missing. The partial results are working proofs. [Density criterion](positive-density.md) · [Cube-free ratios](cube-free-shortfalls.md) · [Mean cancellation size](external-prime-factors.md) · [Prime and square indices](prime-and-square-witnesses.md)

## Checks available for reproduction

The programs in [checks](checks/) use Python's standard library or a C++17 compiler. Run the following from that directory. The last command reads Yuanye Tian's data archive, supplied separately. [Tian's archived data](https://doi.org/10.5281/zenodo.24129877)

```sh
python3 check-cubes.py
python3 test-resultant.py
python3 normalized-check.py
python3 test-cover.py
c++ -std=c++17 -O2 lift-fibers.cc -o /tmp/erdos-291-lift-fibers
/tmp/erdos-291-lift-fibers 200000 > /tmp/erdos-291-fibers.csv
python3 weight-shapes.py /path/to/tian.zip
```

For each odd prime $p\le200000$, the lift computation takes each $1\le d<p$ with $p\mid u_d$ and counts all $0\le r<p$ for which $H_r\equiv-H_d/p\pmod p$, with $H_0=0$. Among the 17,983 primes checked, exactly 11, 43 and 1153 had two distinct parent digits with the same target. The largest number of children summed over parents was 28 at $p=12589$. The largest number of digits taking any one residue was 20, attained at 111863 and 154277. The summed logarithmic weight of two-digit losses was 0.257449956, including 0.231154651 from terminal parents. These finite totals give no bound on the contributions beyond the cutoff.

A separate square-index attempt uses $p=m+r>m$ with $r^2<p$. In this narrow range $\lfloor m^2/p\rfloor=p-2r$, whose reflected harmonic digit is $2r-1$. Thus the first-digit test reduces to $p\mid u_{2r-1}$. The primes outside that range remain uncontrolled.
