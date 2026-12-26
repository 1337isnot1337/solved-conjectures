Start a walk at 0 on the integers, taking independent steps of +1 or −1 with equal probability. For each time k count visits at times 0 through k, including both endpoints. The favourite sites at k are all sites tied for the largest visit count. Let Dₙ count the distinct sites that have been favourites at some time from 0 through n. Count each such site only once.

For the same simple symmetric walk, Dₙ is integrable for each n. Its expectation lies between positive constant multiples of (log n)³ for all sufficiently large n. There are deterministic real numbers 0 < c < C such that almost surely c(log n)³ ≤ Dₙ ≤ C(log n)³ for all sufficiently large n. Almost surely log Dₙ divided by log log n tends to 3.

The companion theorem gives two-sided growth bounds with deterministic constants. The starting time in the pathwise estimate may depend on the walk. It leaves open the existence of a limit for Dₙ divided by (log n)³.

OpenAI Codex developed the written proof for Cinna Davis. The Lean declarations are goals awaiting proof.

P. Erdős and P. Révész, Problems and Results on Random Walks (1987), p. 60, conjecture immediately before Question 3, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=2>

Result and scope, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-favourite-sites/README.md>

Written proof, <https://github.com/1337isnot1337/solved-conjectures/blob/68cc26c74a57448112c1c84acde9ceba54b70076/research/erdos-revesz-favourite-sites/GROWTH.md>

Source comparison and review, <https://github.com/1337isnot1337/solved-conjectures/blob/68cc26c74a57448112c1c84acde9ceba54b70076/research/erdos-revesz-favourite-sites/REVIEW.md>
