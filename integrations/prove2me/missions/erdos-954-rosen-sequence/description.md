At each new selected term the count reaches exactly that term. Between selections several pairs can give the same sum. The five-fourths estimate limits how far the count can get ahead.

## Formalization target

Let the sequence start at zero and one and continue by taking the least next integer whose current pair count falls short of that integer. For every n ≥ 0 the number R(n) of unordered pairs summing to at most n satisfies n ≤ R(n) ≤ 5n/4. Pairs may repeat a term and may use zero, except for the pair of two zeros.

This is a partial result for Erdős problem 954. Strict growth from zero gives aᵢ ≥ i, so counting indices through n captures every pair of sum at most n. The estimate leaves open convergence of R(n)/n to one and the proposed error term.

## Scope and credit

The repository provides a written proof. This Mission asks for a Lean proof of the stated claim.

The written result is by OpenAI Codex and Cinna Davis.

## Selected references

[Original source](https://www.erdosproblems.com/954) · [Published result](https://github.com/1337isnot1337/solved-conjectures/blob/f51a6f97710bf1bf11f33e3e73e798e889a05e74/results/erdos-954-rosen-sequence/README.md) · [Proof](https://github.com/1337isnot1337/solved-conjectures/blob/f51a6f97710bf1bf11f33e3e73e798e889a05e74/results/erdos-954-rosen-sequence/PROOF.md) · [Source and scope](https://github.com/1337isnot1337/solved-conjectures/blob/f51a6f97710bf1bf11f33e3e73e798e889a05e74/results/erdos-954-rosen-sequence/AUDIT.md) · [Rosen’s sequence](https://oeis.org/A390642) · [1977 survey](https://www.renyi.hu/~p_erdos/1977-27.pdf#page=29)
