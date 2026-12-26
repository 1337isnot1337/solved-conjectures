A packing is a partial proper edge coloring of a simple graph using each color from both endpoint lists. At x start the fan with the missing colors. Whenever a current color is missing at a neighbor y, add the color on xy if present. In S join adjacent vertices with a common missing color and write d(x) for their degree in S. In C join two vertices of positive d whose fans intersect if their edge has a color outside both fans. Every edge is counted once.

In any finite triangle-free graph with a maximum packing, suppose that at each vertex x either the list has size at most six or at most five colored edges incident to x have endpoint lists sharing at least two colors. There exists a maximum packing with exactly the same colored support and a subset T of its positive-degree vertices of S where the sum of d(x) over T is at least the number of edges of S plus the number of edges induced by T in C.

This is a sufficient condition for the gain criterion. The alternative can vary by vertex. The smallest uniform cap permitting failure remains between 7 and 46 inclusive.

OpenAI Codex developed the written proof for Cinna Davis. The Lean declarations are goals awaiting proof.

Vamshi Jandhyala, Tuza's conjecture for graphs with an independent set meeting every triangle, Section 7, <https://hexagonmath.org/pdf/2612.03499v1#page=16>

Result and scope, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/README.md>

Written proof, <https://github.com/1337isnot1337/solved-conjectures/blob/873e37c32c351e736178b204ba22e6c0357746ce/research/erdos-167-fan-gain/degree-five.md>

Source comparison and review, <https://github.com/1337isnot1337/solved-conjectures/blob/873e37c32c351e736178b204ba22e6c0357746ce/research/erdos-167-fan-gain/EXTENSION-REVIEW.md>

Earlier parts of the argument are in <https://github.com/1337isnot1337/solved-conjectures/blob/873e37c32c351e736178b204ba22e6c0357746ce/research/erdos-167-fan-gain/five.md> and <https://github.com/1337isnot1337/solved-conjectures/blob/873e37c32c351e736178b204ba22e6c0357746ce/research/erdos-167-fan-gain/six.md>. The source comparison credits Puleo for the numerical inequality in <https://github.com/1337isnot1337/solved-conjectures/blob/873e37c32c351e736178b204ba22e6c0357746ce/research/erdos-167-fan-gain/SOURCES.md>.
