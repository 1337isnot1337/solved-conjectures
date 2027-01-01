# Alon–Tarsi conjecture: fixed autotopism strata

**Status:** Partial result on an open problem.

**Lean status:** partial. [Lean checks the sign criterion and the quotient lift counts](FORMALIZATION.md). The subclass count of Section 4 is not formalized. No independent review or priority claim.

Fixed autotopisms with all row and column cycles even give a constant sign on their stratum. In the involution quotient, a labeled skeleton has an exact signed lift count given by its component parity, and an aligned two-layer subclass has a closed count. This provides no unrestricted nonvanishing claim.

**Results at specific orders.** [Nils Juenemann](https://hexagonmath.org/pdf/2612.00604v1#page=1) reports nonvanishing of the full signed sum at orders 120, 146, 188, 206, 218, 248, 290, 300, 324 and 344. The formula here counts restricted classes and leaves the total sum for general even order undetermined. [Jon McBee’s preprint](https://hexagonmath.org/pdf/2612.01436v1#page=1) treats the extended conjecture at certain odd orders.

**Full signed sums.** Nils Juenemann’s [order $`2p`$ theorem](https://hexagonmath.org/pdf/2612.00719v2#page=2) gives nonvanishing for every prime $`p\ge7`$ that is not a Wolstenholme prime, including the cases $`2p=122,302,326`$. His [order $`4p`$ calculation, Corollary 1.3](https://hexagonmath.org/pdf/2612.03596v1#page=3) settles order 124 and reports coverage of all even orders through 206 using earlier results. He also gives a [modular criterion](https://hexagonmath.org/pdf/2612.00602v2#page=1) for orders $`p+m`$ with $`m\ge3`$ odd and $`p>m`$ prime, and [diagonal constants for orders 11 through 16](https://hexagonmath.org/pdf/2611.01511v1#page=1). These results concern the total counts or diagonal normalization. The formulas here track a prescribed symmetry.

[Juenemann’s 9 December manuscript](https://hexagonmath.org/pdf/2612.00953v1#page=1) gives the congruence $`\mathrm{AT}(2p+1)\equiv 4p^2\pmod{p^3}`$ for every odd prime $`p`$ in the extended convention.

**A limit on congruence methods.** [Dave Goel’s result](https://zenodo.org/records/25550728/files/Goel_Alon_Tarsi_1992_congruences_modulo_divisors_of_n_factorial_cubed_v3.pdf#page=1) shows that for even $`n\gt2`$, a congruence modulo a divisor of $`(n!)^3`$ can detect nonvanishing of the full signed sum only at Drisko orders, where $`n-1`$ is an odd prime. See also the [formalization record](https://github.com/david44hello/paper_alon-tarsi-1992-congruences/blob/c856aef1b5a703523d56068987eaf369d45b04da/README.md). Our formulas describe contributions of individual strata.

[Proof and audit](PROOF.md) · [Two-edge-cut reduction](TWO-EDGE-CUTS.md) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/366)
