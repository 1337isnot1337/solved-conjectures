# Three-digit upper gaps, sources and review

27 December 2026. Partial results on [Komornik’s question](https://github.com/1337isnot1337/solved-conjectures/issues/1759).

## Prior work

The 27 December search missed two earlier preprints by Marlon Moenius. In the [15 December paper](https://zenodo.org/records/25256395/files/paper.pdf#page=3), Theorem 1.1(a) gives exactly the three-digit theorem here. Moenius calls the set of roots of monic integer polynomials with coefficients of magnitude at most two $`E_2`$. For $`q\gt\sqrt2`$ the inequality $`q^3\lt q+2`$ is equivalent to $`q\lt\rho`$. Outside $`E_2`$ his gaps tend to zero. Removing factors of $`X`$ gives our nonzero constant term. The minimal polynomial divides the remaining monic polynomial over the integers, so the norm restriction follows as well. Corollary 1.2 covers rational and transcendental bases all the way to $`1.53660`$, including $`3/2`$.

Both proofs use the signed blocks $`0,+00,-00`$. See [Section 4.1](https://zenodo.org/records/25256395/files/paper.pdf#page=12). Moenius [identifies the methods he took from Davis’s 12–14 December work](https://zenodo.org/records/25256395/files/paper.pdf#page=2), including the transfer to gaps and the argument using porosity. The [conjugate corollary](three-digit-conjugates.md) here uses the spacing at both ends of a collision to bound every conjugate. The norm bound alone would give no such annulus. We make no priority claim for it.

Theorem 1.3 of the same preprint treats almost every base between the square root of two and the golden ratio. The [Salem paper, Theorem 1.1](https://zenodo.org/records/25312807/files/komornik-salem-paper.pdf#page=2), treats all Salem bases in that interval above $`\sqrt2`$. This comparison concerns statements and methods. We did not rerun Moenius’s finite checks.

## What the project proves

[Akiyama and Komornik, version 1, Section 7, Question (2)](https://arxiv.org/pdf/1103.4508v1#page=14) ask for vanishing upper gaps of the distinct finite binary sums at all non-Pisot bases between one and the golden ratio. See also [Feng, p. 183](https://ems.press/content/serial-article-files/32096?nt=1#page=3) and [Dajani and Jiang, Conjecture 1.2](https://arxiv.org/pdf/1703.02172#page=3). The proof addresses the full limit on a restricted set of bases. In particular $`q=3/2`$ works. More generally, in $`\sqrt2\lt q\lt \rho`$ with $`\rho^3=\rho+2`$, the possible exceptions form a countable set of algebraic integers. Every conjugate of an exception lies in the open annulus $`\gamma^{-1}\lt |z|\lt \gamma`$ where $`\gamma\gt 1`$ solves $`\gamma^3=\gamma^2+2`$.

[Feng’s Theorem 1.4](https://doi.org/10.4171/JEMS/587) and the [square-Pisot result](https://github.com/1337isnot1337/solved-conjectures/blob/31821b550975a3a122f77017c58a57c3ac3f4ed9/results/komornik-upper-gaps/square-pisot.md) cover the range through $`\sqrt2`$. The previous [almost-everywhere theorem](https://github.com/1337isnot1337/solved-conjectures/blob/31821b550975a3a122f77017c58a57c3ac3f4ed9/results/komornik-upper-gaps/sparse-remainders.md) goes beyond $`\rho`$ but does not decide a given rational parameter by its measure conclusion. The [Garsia result](https://github.com/1337isnot1337/solved-conjectures/blob/31821b550975a3a122f77017c58a57c3ac3f4ed9/results/komornik-upper-gaps/expanding-bases.md) assumes an expanding algebraic integer of absolute norm two. The [earlier universal expansion proof](https://github.com/1337isnot1337/solved-conjectures/blob/31821b550975a3a122f77017c58a57c3ac3f4ed9/results/komornik-upper-gaps/universal-expansions.md) gives a bounded choice of depths. The [density estimate](https://github.com/1337isnot1337/solved-conjectures/blob/1b7f7478aea93a45c0a0d83588e2c371e27b15f2/research/komornik-upper-gaps/residual-limits.md) still allows exceptional depths.

I searched by the original authors, paper and problem number, the upper limit of gaps, non-Pisot binary spectra, rational and transcendental bases, the value $`3/2`$, universal expansions and signed words. I checked both repository branches, the existing entry and the earlier publications in the tracking issue. That search did not locate the preprints listed above. The proof combines the earlier translation lemma and maximal-gap construction with a signed system of variable block lengths. Branches differ at a zero against a sign, which forces a monic polynomial if they collide.

## Direct checks

At $`q=3/2`$ one may use $`b=37/40`$ since $`9/10\lt 37/40\lt 18/19`$. Then $`a=53/135`$, $`b/q=37/60`$ and the initial $`r_0=1/2`$ lies in the switch interval. The zero block gives $`3/4`$ and the positive signed block gives $`-9/16`$. The possible shifts for the mean in a three-digit block are $`-5/2,-1/2,1/2,5/2`$. Their unit neighborhoods cover $`[-27/8,27/8]`$. No polynomial enumeration is needed since every rational algebraic integer is an integer.

The proof uses no numerical assumption or computational certificate. The exact bounds on the intervals, the count of words, the comparison at neighboring radii and the limiting argument apply to the entire stated range.

## Independent written checks

The [reviewed research versions](https://github.com/1337isnot1337/solved-conjectures/tree/aa7ce3130f60ae8e3998bd921b0de29f742655de/research/komornik-upper-gaps) have the following Git blobs and SHA-256 digests.

* [Three-digit proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/komornik-upper-gaps/three-digit-blocks.md), `e218e4862b3d166a6b49b6321553ea4512e403f6` and `a4fc83be7b61ba3c71164b89195095cdbb1e5850a02f95dce4057f7ce75499a0`.
* [Restriction on conjugates](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/komornik-upper-gaps/three-digit-conjugates.md), `61a61edcdb49a194f0cc05c186bfd450647166c7` and `e56cc1dfdabf55286a3e8cdd5a2de081a2df19043d7271a1f7a96462667e2c7b`.

Two independent agent readers checked the three-digit proof and found no mathematical objection. One also checked the full porous translation lemma in Section 1 of the cited universal expansion proof, SHA-256 `6cd1173890e464a6913e78a34f590fe6779cdf864fa35ba176a2939a718e5edc`. This reader suggested using the spacing of nonzero digits to bound small conjugates. The other reader took the translation lemma as an input and separately checked the resulting two-sided restriction, including the starting block that avoids exact hits at zero.

The reviews checked the signs at the switch, the stopping lengths and first different digit, the full orbit used for porosity, the scale change in the covering argument, the centering and the positive separation between the two translated gaps. The spacing bounds remain strict at equality in the geometric series comparison because the words are finite. These are internal mathematical checks. There is no Lean verification of these arguments, external referee report or independent priority audit. The unrestricted problem remains open.
