For simple symmetric walk from zero in dimension d, consider the sites visited at times 1 through n. A covered cube is an axis-aligned lattice cube of integer radius all of whose sites have been visited. Retain each distinct centre z attaining the largest radius R_n. A record for radius r is the first positive n with R_n ≥ r.

For every d ≥ 3 the set of maximizing centres is nonempty for every path and n ≥ 1. Almost surely every radius has a record, log(1+‖z‖)/log n tends to 1/2 uniformly over the maximizing centres, and for every vector v there are strictly increasing positive radii with strictly increasing record times n along which z/√n tends to v simultaneously for all maximizing centres.

For each d ≥ 3, choose a centre z uniformly among distinct maximizers at deterministic time n. If T is the first visit during times 1 through n to any point of its cube, then (T/n,z/√n) converges in law to (U,√(U/d) Z), where U is uniform on [0,1] and Z is an independent standard Gaussian vector. Both averages exist for every bounded continuous test function.

This answers the question on escape of the centre under the coordinate cube convention. Each record subsequence may depend on the vector and the walk. The conclusion holds under arbitrary choices among ties.

OpenAI Codex developed the written proof for Cinna Davis. The Lean declarations are goals awaiting proof.

P. Erdős and P. Révész, Problems and Results on Random Walks (1987), Question 17(b), pp. 63–64, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=5>

Result and scope, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-covered-cube-centres/README.md>

Written proof, <https://github.com/1337isnot1337/solved-conjectures/blob/b2825c1d7363270a2db38f96f2d39856debea0dd/research/erdos-revesz-covered-cube-centres/PROOF.md>

Source comparison and review, <https://github.com/1337isnot1337/solved-conjectures/blob/b2825c1d7363270a2db38f96f2d39856debea0dd/research/erdos-revesz-covered-cube-centres/REVIEW.md>
