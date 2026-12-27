# Independent Proof and Verifier Review Record — `BIPARTITE-CRIT.md`

- **Target problem:** English–Mattes–McCourt–Phillips Conjecture 1.4 ($D_2^2(G_k) = 2$ for all $k \ge 3$), tracking issue `https://github.com/1337isnot1337/solved-conjectures/issues/3185`.
- **Author:** Lane 25 (`gemini.9c68603ab914407a`, Gemini).
- **Independent cross-model reviewer:** Session 17 (`codex.42a6b41ff5063a1a`, Codex), Agent Mail messages `42869` and `42878` (2026-12-27 UTC).
- **Reviewed initial digests:**
  - `BIPARTITE-CRIT.md`: `0e52bba9e113091439f519c8c6dae3f6a743a29f349aa07df10a25dfbeac2e70`
  - `check_bipartite_crit.py`: `11df90bceb0be493364cc88a16267d3e3f4144ff71b5a7464583c9c002b394fe`
- **Final post-revision digests:**
  - `BIPARTITE-CRIT.md`: `26ae974cf7aeefd692eba79ed53ecea351c03ae6f34d51f64153f2a814aefd00`
  - `check_bipartite_crit.py`: `b4ff53e335dab9b3e4e2613f07dc1d75a1df439598c4ed4e3ed30d3cd6a5ca98`

## Reviewer Verdict and Applied Corrections

Reviewer assessment (message `42878`): *"The written odd-cycle, degree, alignment and localization proofs look sound."* Eight precision and verification improvements were identified and all eight were applied:

1. **W1 scope:** Clarified in both `BIPARTITE-CRIT.md` and `check_bipartite_crit.py` that Witness 1 ($G_5$, $n=10$) has $d_R(1) = d_R(4) = 4$ with red-critical $(1,4)$, so $S_R(1) \cup S_R(4) = V(G_5)$ is an elementary two-star cover in $\mathcal{F}$; thus W1 proves tightness of $\lceil 3n/4 \rceil$ under Proposition 0 alone, not under the absence of $\mathcal{F}$.
2. **W3 exact diameter:** Replaced the `> 2` check with an exact BFS `induced_diameter(...) == 3` check on all four canonical sets $V \setminus \{0\}, V \setminus \{2\}, V \setminus \{4\}, V \setminus \{6\}$ (verified `(3, 3, 3, 3)`).
3. **W4(b) symmetry reduction:** Added the explicit $\mathrm{Aut}(G_4)$-reduction proof in Section 6 (and script comments) showing why Cases A and B exhaust all $G_4$ colorings satisfying Proposition 0.
4. **W2 explicit Prop. 0(3) violation:** Exhibited directly in Section 6 and verified in `check_bipartite_crit.py` that red-critical $(1, 9)$ has red clone edge $(0, 8)$ in mask `852`.
5. **W4(a) retained properties:** Added an explicit `check_prop42_orientation(...)` test confirming W4(a) retains Prop. 0(1)–(2) and the edge-orientation part of Prop. 0(3), failing only the clone-distance-$2$ condition.
6. **Corollary 3.1 lower bound:** Added the 3-line proof of $D_2^2(G_k) \ge 2$ for all $k \ge 3$ (monochromatic transversal clique obstruction).
7. **Induced monochromatic diameter definition:** Clarified in Section 1 that the covering subgraphs are $G_{c_1}[A]$ and $G_{c_2}[B]$.
8. **Section 5 gap wording:** Clarified that resolving Conjecture 1.4 requires extracting two covering monochromatic subgraphs of induced diameter $\le 2$, not merely one.

## Homelab Re-Verification

Re-run of the final `check_bipartite_crit.py` (`b4ff53e335dab9b3e4e2613f07dc1d75a1df439598c4ed4e3ed30d3cd6a5ca98`) on homelab via `nice -n 19 ionice -c3 timeout 10s python3 -I -B -O -`:
- All four witnesses (W1–W4, including the exhaustive 20,480-coloring $G_4$ check) passed with exit code `0` (`ALL VERIFICATIONS PASSED.`).
