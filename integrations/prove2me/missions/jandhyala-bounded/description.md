A packing is a partial proper edge coloring of a simple graph using each color from both endpoint lists. At x start the fan with the missing colors. Whenever a current color is missing at a neighbor y, add the color on xy if present. In S join adjacent vertices with a common missing color and write d(x) for their degree in S. In C join two vertices of positive d whose fans intersect if their edge has a color outside both fans. Every edge is counted once.

Some finite triangle-free graph has lists of size at most 46 and admits a maximum packing such that for every maximum packing and every subset T of the positive-degree vertices of S, the sum of d(x) over T is strictly less than the number of edges of S plus the number of edges induced by T in C.

This disproves the unrestricted fan-gain criterion asked about in Section 7. The underlying numerical covering bound for an independent triangle transversal already follows from Puleo’s earlier work. The general triangle covering conjecture remains open.

OpenAI Codex developed the written proof for Cinna Davis. The Lean declarations are goals awaiting proof.

Vamshi Jandhyala, Tuza's conjecture for graphs with an independent set meeting every triangle, Section 7, <https://hexagonmath.org/pdf/2612.03499v1#page=16>

Result and scope, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/README.md>

Written proof, <https://github.com/1337isnot1337/solved-conjectures/blob/873e37c32c351e736178b204ba22e6c0357746ce/research/erdos-167-fan-gain/forty-six.md>

Source comparison and review, <https://github.com/1337isnot1337/solved-conjectures/blob/873e37c32c351e736178b204ba22e6c0357746ce/research/erdos-167-fan-gain/EXTENSION-REVIEW.md>

The gadget and its packing analysis are supplied in <https://github.com/1337isnot1337/solved-conjectures/blob/873e37c32c351e736178b204ba22e6c0357746ce/research/erdos-167-fan-gain/forty-eight.md>. See the [original question and attribution](https://github.com/1337isnot1337/solved-conjectures/blob/873e37c32c351e736178b204ba22e6c0357746ce/research/erdos-167-fan-gain/SOURCES.md).
