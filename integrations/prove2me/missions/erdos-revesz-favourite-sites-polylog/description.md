Start a walk at 0 on the integers, taking independent steps of +1 or −1 with equal probability. For each time k count visits at times 0 through k, including both endpoints. The favourite sites at k are all sites tied for the largest visit count. Let Dₙ count the distinct sites that have been favourites at some time from 0 through n. Count each such site only once.

There exists a real exponent p > 0 such that, with probability one, there is an integer N ≥ 3 for which every integer n ≥ N satisfies Dₙ < (log n)ᵖ.

This is the conjecture preceding Question 3. The count uses all favourite sites ever recorded, including ties. The proof works for every fixed exponent greater than three.

OpenAI Codex developed the written proof for Cinna Davis. The Lean declarations are goals awaiting proof.

P. Erdős and P. Révész, Problems and Results on Random Walks (1987), p. 60, conjecture immediately before Question 3, <https://users.renyi.hu/~p_erdos/1987-26.pdf#page=2>

Result and scope, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-revesz-favourite-sites/README.md>

Written proof, <https://github.com/1337isnot1337/solved-conjectures/blob/68cc26c74a57448112c1c84acde9ceba54b70076/research/erdos-revesz-favourite-sites/PROOF.md>

Source comparison and review, <https://github.com/1337isnot1337/solved-conjectures/blob/68cc26c74a57448112c1c84acde9ceba54b70076/research/erdos-revesz-favourite-sites/REVIEW.md>
