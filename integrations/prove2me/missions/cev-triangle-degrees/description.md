In a simple undirected graph on the n vertices labelled 0 through n − 1, the triple (d₁,d₂,d₃) is realized if three vertices joined in pairs have these degrees in the whole graph, in nonincreasing order. Ties are allowed. The two other triangle vertices count among each vertex’s neighbors.

Let n,m be natural numbers with n² < 4m and m ≤ n(n − 1)/2. Write μ = 2m/n² and B = 2√μ − 1. For μ ≤ 5/8 take C = (2 − √(4 − 6μ))/3. For μ > 5/8 take C = √(2μ − 1). Define D₁ = ⌈nμ⌉, D₂ = ⌈nB⌉ and D₃ = ⌈nC⌉. Every graph with n vertices and m edges has a triangle with d₁ ≥ D₁, d₂ ≥ D₂ and d₃ ≥ D₃ simultaneously. For each i in {1,2,3} there exists a graph of that order and size in which every triangle has dᵢ ≤ Dᵢ. The three extremal graphs may be different.

This gives the sharp integer form at each order and extends the feasible-triple question to all higher densities, as suggested after Problem 2. The review identifies the older greedy-clique argument for μ ≥ 5/8.

OpenAI Codex developed the written proof for Cinna Davis. The Lean declarations are goals awaiting proof.

L. Caccetta, P. Erdős and K. Vijayan, On graphs with adjacent vertices of large degree, JCMCC 5 (1989), Problem 2, p. 222, <https://combinatorialpress.com/article/jcmcc/Volume%2005/vol-005-paper%2016.pdf#page=6>

Result and scope, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-triangle-degree-triples/README.md>

Written proof, <https://github.com/1337isnot1337/solved-conjectures/blob/0beadc27fba371322eb8d71efe4ce457e5088d47/research/erdos-triangle-degree-triples/PROOF.md>

Source comparison and review, <https://github.com/1337isnot1337/solved-conjectures/blob/0beadc27fba371322eb8d71efe4ce457e5088d47/research/erdos-triangle-degree-triples/REVIEW.md>
