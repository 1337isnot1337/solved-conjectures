# Independent pairs in minimal systems need not form an independent triple

**Question.** F. García-Ramos and H. Li, [Local entropy theory and applications](https://arxiv.org/abs/2401.10012), Question 4.38. If $`(x_i,x_j)`$ is an IT-pair for all $`1\le i,j\le k`$ in a minimal action with an invariant probability measure, is $`(x_1,\dots,x_k)`$ an IT-tuple? The authors also do not know the answer for IE-tuples and IN-tuples.

**Answer.** No, for all three notions, already for the group $`\mathbb Z`$ and $`k=3`$. For every $`k\ge3`$ there is a minimal subshift on $`k`$ letters with $`k`$ distinct points such that every $`k-1`$ of them form an IE-tuple and an IT-tuple (and so an IN-tuple), while all $`k`$ do not form an IN-tuple (and so neither an IT-tuple nor an IE-tuple).

**Idea.** Let $`T`$ be the orbit closure of $`v_2(n)\bmod k`$, where $`v_2(n)`$ is the exponent of $`2`$ in $`n`$. Let $`W`$ be a minimal subshift with positive entropy whose periods are odd. Then $`T\times W`$ is minimal. In the image system the symbol $`t_n`$ forbids one of the $`k`$ letters at time $`n`$, and $`w_n`$ chooses one of the other $`k-1`$. Along any $`m`$ times $`T`$ shows at most $`km^2`$ patterns, so the image shows at most $`km^2(k-1)^m`$, which is less than $`k^m`$ for large $`m`$. Three points of $`T`$ that differ at one time only give the independent pairs.

**Files.** [PROOF.md](PROOF.md) has the complete proof. [check_pairs.py](check_pairs.py) counts the patterns of $`T`$ along random sets of times and compares the count with $`km^2`$. The proof does not use it.

**Status.** Written proof, independent review pending. Discovery issue: https://github.com/1337isnot1337/solved-conjectures/issues/3529.
