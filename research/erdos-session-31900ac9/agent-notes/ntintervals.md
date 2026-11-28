# ntintervals agent notes (2026-11-28)

Problems: #1203, #826, #452, #1184.

## Status evidence (collected so far)

### #1203  F(n)=max_k omega(n+k) loglog k/log k -> infinity?
- Page (cached, last edited 07 Apr 2026): statement + "easy F(n)>=1-o(1)", see also 248, 679, 890. 0 comments, 0 proof claims.
- Forum thread https://www.erdosproblems.com/forum/thread/1203 : no comments (fetched with curl; WebFetch gets 403).
- formal-conjectures 1203.lean: `research open`; variants.lower_bound solved.
- Lau, arXiv:2604.15042 (v3 13 Oct 2026) "On the number of prime factors of consecutive integers": Theorem: infinitely many n with
  Omega(n+k) <= C log k for all k>=2. Conjecture 2 (random-model): for every eps, all large n have k>=2 with omega(n+k)>(1-eps)log k.
  Section "Conditional falsity of #679": Conj (strong average numbers): every interval (x - C log x sqrt(loglog x), x] contains m with
  omega(m) >= loglog m.  [In the + direction this would give F(n) >~ logloglog n -> infinity.]
  Lau does not mention #1203.

### #826  tau(n+k) << k for all k, infinitely many n?
- Page: Lau [La26] proved tau(n+k) << k^C. Forum: 2 comments (Alfaiz: Lau; Dogmachine). formal: research open.
- Lau v3: Corollary tau(n+k) << k^C (comment in source: C=10^11 fine). "The same random model predicts that the exponent 1
  in Conjecture 826 is optimal"; conditional (short-interval conjecture) argument that tau(n+k) << k^{1-eps} is impossible.

### #452  longest interval in [x,2x] with omega(n)>loglog n throughout
- Page (last edited 28 Oct 2025). Forum: WillSawin (04 Jul 2026): upper bound x^{O(1/sqrt(loglog x))} via 3 moments; "reverse problem".
  RomanArtekh (28 Sep 2026): upper bound x^{(1+eps)/loglog x} (sieve + size), CRT constant optimal for divisibility certificates,
  numerics L(10^8)=39 etc., heuristic L(x) ~ log x. Link to AI-assisted writeup erdosproblemaday.com/day/452-omega-loglog-run.

### #1184  f(n,k)=#{i<=k: P(n+i)>k}; f=(1-rho(alpha)+o(1))k for n=k^{alpha+o(1)}?
- Page (last edited 06 Apr 2026); forum: JakeMallen notes corrected statement (1-rho). formal: research open.
- Equivalent to: number of k-smooth integers in (n,n+k] is (rho(alpha)+o(1))k, i.e. y-smooth numbers in intervals of length y=x^{1/alpha}.
- Hildebrand (1986a), Theorem 5.1 in Hildebrand-Tenenbaum survey (JTNB 5 (1993) 411-484): Psi(x+z,y)-Psi(x,y) ~ z rho(u) for
  x y^{-5/12} <= z <= x (y >= exp((log log x)^{5/3+eps})). With z=y=x^{1/alpha} this needs alpha <= 17/12.
  Survey: Granville (1993b) indicates exponent 5/12 can be raised "possibly to 1-eps" (would give alpha<2).
