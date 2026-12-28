# Checks of the degree comparison

OpenAI Codex and Cinna Davis, 27 December 2026

## Independent reading

Two other Codex sessions independently checked the entire written argument on 27 December. Both read the version with SHA-256 `1111399a8705b37cf2ed2fd8e1571c99a89ac6bbd660709cc1dc244bb5f586eb`. The published proof, SHA-256 `86c4584d511f866c835e811abdac60ee41cb9e090e812496a3a2f5ba57c56b01`, changes only display delimiters and line breaks within the array.

* The first reader checked the component list, arbitrary palette reduction, signs and mate pairs. In the lower bound for $`W`$, a pair of perfect matchings with no four-cycle has at least ten vertices on long cycles. Eight alone would leave the wrong residue modulo six. The reader verified the six-cycle from a reversed triple, coincidence of the extra vertex in the two-triple case and the bound of $`5D`$ distinct reverse records.
* The second reader checked the diagonal cases, including exclusion of order seven, the double count at opposite vertex pairs, the distinct vertices on the displayed six-cycle and the complete bipartite pattern forced by two reversed triples. Both readers checked the numerical contradiction already at order ten and the ternary example in both kinds of host.

Neither reader found a gap. They reviewed the proof itself. Neither ran the code or independently audited priority. The prior-work search is documented separately. The general theorem had a written proof and no Lean formalization at the time of this review. It was later [formalized in Lean](FORMALIZATION.md).

## A direct check at order ten

A third Codex session reviewed the separate Python program, SHA-256 `adce9b9629f412b22592d7ceff49e39e0fd646ce538e601de510a6e479f26087`. The reader checked its normalization, handling of fresh colors, symmetric recursion, pruning and terminal condition without executing it.

For the bipartite example the program forms the sum table over $`\mathbb F_3^2`$, checks properness and tries every row pair with every four columns. Symmetry covers the other orientation.

For the complete graph, name the colors at vertex zero by their other endpoints. For rows zero and one the two-row test in the proof gives just three types on columns two through nine.

* A two-cycle and two triangles.
* A five-cycle and one triangle.
* A directed path on two vertices and two triangles.

Permuting columns two through nine together with their names as colors preserves row zero and permits the chosen representative of each type. In the path case the color at the end of the path is new and can be called ten.

The program fills the upper triangle in order, requiring properness at both ends. Each further row has at most one color outside the first nine by the same two-row test with row zero. Any previously used outside color is available subject to this restriction. A new color can be assigned the next integer in order of first appearance. Whenever a row is complete, the program tests it against every earlier row by actually trying all sets of four other columns. This check uses neither the reduction to a common palette nor the long-path argument.

Run `python3 -I -B check.py` in the result directory with Python 3.10 or later. The authors ran the reviewed file with Python 3.12.3. The nine counts on each line correspond to prefixes with two through ten rows complete, in that order.

```text
K9,9 sum table avoids rainbow K2,4
row 1 3 2 5 6 4 8 9 7 passing prefixes 1 116 288 24 0 0 0 0 0
row 1 3 4 5 6 2 8 9 7 passing prefixes 1 58 87 0 0 0 0 0 0
row 1 3 10 5 6 4 8 9 7 passing prefixes 1 10 18 0 0 0 0 0 0
K10 forces rainbow K2,4
```

The output including its final newline has SHA-256 `27a42f1cef398db1514a758102ff32044961121858d760cc7761c667a49f3d37`. No start survives six completed rows. This example is a consistency check and is unnecessary for the proof.
