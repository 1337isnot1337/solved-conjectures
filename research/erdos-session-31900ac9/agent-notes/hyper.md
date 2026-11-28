# hyper agent notes (problems #643, #665, #1157), 2026-11-28

## Status evidence (in progress)

### #643
- Page (cached): f(n;3) << n^2, f(n;3) > C(n,2) inf. often (Fu84); PiVe09: f(n;3) <= (13/9)C(n,2);
  Fu84: C(n-1,t-1)+floor((n-1)/t) <= f(n;t) < 3.5 C(n,t-1), conj. lower bound sharp for t>=4;
  PiVe09: 1 <= limsup f/C(n,t-1) <= min(7/4, 1+2/sqrt t); Fu84: f(n;3)/C(n,2) converges.
- formal-conjectures 643.lean docstring: HMY26 = Huang, Ma, Yang, "Extremal hypergraphs without generalized
  4-cycles", arXiv:2609.37744 (2026), Thm 1.2: exact ex = C(n-1,t-1)+floor((n-1)/t) for t>=4, n large.
  "The case t = 3 remains open."  => only open part: is lim f(n;3)/C(n,2) = 1 ?

### #665
- Page: ShSi85 conditional NO under prime-power conjecture (embedding into projective plane of order ~ sqrt n + O(1)).
  So a YES would need projective planes of all orders with bounded gaps; a NO needs nonexistence of planes -> hopeless.

### #1157
- Page: "very difficult and general question". Determine ex_r(n, F) for all (r,k,s). Hopeless as stated.

## UPDATE 1 (status)
### #643: RESOLVED (YES) by two 2026 preprints
- Forum thread https://www.erdosproblems.com/forum/thread/643 : Adenwalla (03 Oct 2026) points to arXiv:2609.37744.
- arXiv:2609.37744 (Huang, Ma, Yang, 29 Sep 2026) "Extremal hypergraphs without generalized 4-cycles":
  proves Füredi's conjecture f_r(n) = C(n-1,r-1)+floor((n-1)/r) for fixed r>=4, n large; characterizes extremal graphs.
- arXiv:2610.34038 (Leilei Zhang, 25 Oct 2026, v1, 17pp) "Extremal 3-uniform hypergraphs without generalized 4-cycles":
  Thm 1.3: every C4^3-free 3-graph has 2|E| <= |shadow| + |D(H)| where D(H) = {xy : exists ab with xab, yab in E}.
  Thm 1.4: f_3(n) <= C(n,2) for EVERY n, equality for n>=5, n = 1,5 mod 20 (Füredi: all triples of blocks of S(2,5,n)).
  Proof: charging (local weight inequality + transfer).
- Together: f(n;t) = (1+o(1)) C(n,t-1) for all t>=3 (lower bound C(n-1,t-1)+floor((n-1)/t)).  Note Erdős's f is
  ex+1, irrelevant asymptotically. formal-conjectures docstring ("t=3 remains open") lags behind Zhang.
- Remaining: only "estimate f(n;t)" in full exactness for t=3 (exact value for n not = 1,5 mod 20) - not the asked question.
### #665: OPEN, but equivalent (via ShSi85 embedding) to bounded gaps between projective-plane orders. Tractability 1.
### #1157: OPEN, general Brown-Erdős-Sós problem; forum thread empty. Tractability 1.
