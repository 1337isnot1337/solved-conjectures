# Erdős #1082 — Parking Notes (`solver-11`)

- Part (ii) (single point seeing $\lfloor n/2 \rfloor$ distances) is already disproved by Harborth's $H_8$ ([ErFi97b]/[Fi02]).
- Part (i) (total distinct distances $\ge \lfloor n/2 \rfloor$ with no 3 collinear) has heavy Dec 2026 partial literature:
  - Small $n$ proved through $n \le 25$ (`sallerk` $n \le 15$, `Puniru01` $n \le 23$, `aksbhaskar` $n = 24, 25$).
  - Two-circle + 1 point configurations proved (`Puniru01`).
  - Ineffective large-$`n`$ proof proposed in `Puniru01/erdos-1082-note/working-paper/large-orders/Asymptotic.pdf`.
- Our concentric-ring probe (`probe_rings.py`, $m = 5..24$) confirmed zero counterexamples.
- **Obstruction**: A complete resolution for all $n$ requires either a counterexample at $n \ge 26$ spanning $\ge 3$ circles (unlikely given the asymptotic structure theorem) or making the large-$`n`$ proof effective AND closing the entire finite gap $26 \le n < N_0$.
- Parking claim to pivot to a higher-tractability genuinely open target.
