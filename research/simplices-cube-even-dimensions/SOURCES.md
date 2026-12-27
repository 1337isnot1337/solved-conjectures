# Sources

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

## The question

- M. Nevskii and A. Ukhalov, *Five-dimensional perfect simplices*, [arXiv:1709.06068](https://arxiv.org/pdf/1709.06068v3.pdf#page=5). Page 5: "For even numbers $`n\ge4`$, the problem of existence of simplices with the condition $`S\subset Q_n\subset nS`$ is unsolved." The paper proves $`\xi_5=5`$ and $`\xi_9=9`$.
- M. Nevskii and A. Ukhalov, *Estimates for interpolation projectors and related problems in computational geometry*, 2021, [arXiv:2108.00880](https://arxiv.org/pdf/2108.00880v1.pdf#page=24). Page 24 says that no even $`n`$ with $`\xi_n=n`$ has been found and that it is unclear whether one exists. The inequality $`\xi_n\ge n`$ and the table of bounds for small $`n`$ are in the same survey.
- M. Nevskii, *Geometric estimates in linear interpolation on a cube and a ball*, 2024, [arXiv:2402.11611](https://arxiv.org/pdf/2402.11611v1.pdf#page=12). Page 12: "it is still unknown whether there exists an even $`n`$ such that $`\xi_n(Q_n)=n`$."

## The odd case and recent work

- Y. Shmalo, *Perfect simplices in odd-dimensional cubes and the strictness threshold for linear interpolation*, 1 December 2026, [Zenodo 24708268](https://doi.org/10.5281/zenodo.24708268). It proves $`\xi_n=n`$ for all odd $`n`$ with simplices built from binary trees. For even $`n`$ it gives $`\xi_n\le n+\frac2{n+2}`$, and it contains a simplex with $`\xi(S)=\frac{225}{28}`$ in dimension 8. The last section says that the even case is still unknown.
- Y. Shmalo, *Simplices in a cube with a coordinate taking two values*, 2 December 2026, [Zenodo 24751343](https://doi.org/10.5281/zenodo.24751343). It proves that a simplex with $`\xi(S)=n`$ and $`n`$ even has at least three different vertex values in every coordinate. Our examples agree with this. It also lists the even case as open.

## The survey on the Banach–Mazur distance

- M. Lassak and S. J. Szarek, *Banach–Mazur distance and related methods of comparing convex bodies*, November 2026, [arXiv:2611.21947](https://arxiv.org/pdf/2611.21947v1.pdf#page=47). Definition 5 (page 29), Definition 6 (page 34), Theorem 17 (page 31), Theorem 28 and Problem 25 (page 47).

## Search for earlier answers

On 27 December 2026 we searched arXiv, Zenodo and DataCite, OpenAlex, the issues and both branches of this repository, public collections of AI results on GitHub, and the web. Search terms included the names of Nevskii and Ukhalov, perfect simplices, absorption index, and simplex, cube and homothety. We found the two papers of Shmalo above and no treatment of the even case after them. We also looked at the public repositories of both papers, last changed on 25 and 27 December 2026. We did not have access to all later papers in the Yaroslavl journal *Modeling and Analysis of Information Systems*.
