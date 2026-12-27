# Hierarchically closed fractional intersecting families with distinct set sizes

**Status: written proof, independent review requested. Not Lean verified.** Tracking issue: https://github.com/1337isnot1337/solved-conjectures/issues/3270 .

A family of subsets of $[n]$ is *$r$-closed $\theta$-intersecting* if the intersection of any $q$ distinct members, $2\le q\le r$, has size $\theta|A|$ for one of these members $A$. Balachandran, Bhattacharya, Kher, Mathew and Sankarnarayanan (Electron. J. Combin. 30(4), 2023, P4.37, https://arxiv.org/pdf/2211.02540v3#page=17 ) ask about families whose members have pairwise distinct sizes:

- Question 4.4: are there at most $O(\sqrt n)$ members?
- Question 4.5: are there at most $o(n)$ members?

**Result.** For every rational $\theta\in(0,1)$ and every $r\ge 3$ the maximum has order exactly $\sqrt{n\log\log n}$, with constants depending only on $\theta$. The answer to Question 4.4 is therefore no, and the answer to Question 4.5 is yes. The families that show the lower bound are $r$-closed for all $r$ at once.

A second theorem confirms the authors' belief (page 16) that families of exceptional sets have $O(\sqrt n)$ members.

## Files

- [PROOF.md](PROOF.md): complete proof of both theorems.
- [check_construction.py](check_construction.py): exact checks of small cases. It builds the towers and complete families (up to 513 sets), tests all pairs and triples and random larger tuples, tests the lemmas of the upper bound on these families, and tests the numerical inequalities of the lower bound for heights 2 to 9.

Run `python3 check_construction.py`, which takes about two minutes, or split it into independent parts such as `python3 check_construction.py 0 1 2 numbers` and `python3 check_construction.py 3 4 tower`.

## Scope

- The constants are not optimised and no limit constant is claimed.
- Problems 4.1 to 4.3 of the paper, on the exact maxima of families with repeated sizes, stay open here.
- The case $r=2$ is not covered.
