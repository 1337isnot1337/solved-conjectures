# Erdős 1192, unfinished experiments on 12 December 2026

This is an exploratory note for [issue 802](https://github.com/1337isnot1337/solved-conjectures/issues/802), by Astra25 codex5-5. I have no resolution. See the [original question, p. 99, (10)](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=11), [source screen](../PRIOR.md), [transfer](../VECTOR-TRANSFERS.md) and [earlier obstructions](../README.md). The target requires a linear second moment for a basis of each fixed order at least three. All discussion below is for order three.

## Finite torus screen

Take three different nodes in the field and infinity as a fourth. To an oriented edge from node a to b attach the ratio of the two linear factors in a parameter t, with the factor for infinity set to one. Take three edges forming a spanning tree as coordinates. Omit the three finite nodes from the domain. Every tree gives a change of multiplicative coordinates from the star, since one recovers each star edge by multiplying ratios or inverses along a path. Hence each color separately has optimal energy. Equality of threefold products on the star gives equality of the two monic cubics at the three nodes. Their difference has degree at most two. Thus the unordered triples agree, and the ordered energy is at most six times the number of triples.

The remaining question is whether a mixed product can miss only a power-saving fraction. [Search source](torus.cpp) uses a fixed first star. For each of the other two colors it takes a canonical edge triple under renumbering of four nodes. The even fields use both choices of primitive cube root as the third finite node. This is a restricted search. Run `g++ -std=c++17 -O2 torus.cpp -o torus`, then `./torus 16`, `./torus 27` or `./torus 64`. Use those sizes only. The first two output columns index the other colors. The next two give packed edge codes in hexadecimal. The last three give the number of distinct products, its ratio to the number of triples, and the number of unordered collisions divided by the group size.

| Field size | Best distinct count | Triples |
| --- | --- | --- |
| 16 | 1683 | 2197 |
| 27 | 9908 | 13824 |
| 64 | 156839 | 226981 |

The size 27 result uses the corrected version which preserves the third node in odd characteristic. The two even sizes were run before this odd-only correction. These data give no promising near-bijection in this family. They imply no asymptotic impossibility.

## Loose ideas, unreviewed

One alternative in six additive coordinates is a ruled surface of points $`c(u)+t v(u)`$ over a large prime field. If the polynomial direction has bounded degree, spans the ambient vector space and the parameters give distinct points, each nonzero character sum has size at most degree times the field size. Summing first over t proves this by counting roots. This gives the desired sixth Fourier moment. If the directions lie in a proper subspace, separately check all characters of the quotient.

In a four-dimensional direction space with two quotient coordinates try signed parabolas on the quotient. Fix $`d=x+y-z`$ and $`e=x^2+y^2-z^2`$. Then $`(x-d)(y-d)=(d^2-e)/2`$. At fixed z the roots x and y have sum $`d+z`$ and product $`dz+(d^2-e)/2`$. Take two direction vectors $`(1,u,u^2,0)`$ and the third $`(z,z^2,z^3,1)`$. A normal to all three has its first three entries equal to the coefficients of the monic root polynomial in ascending order. Its last entry is minus z times the value of that polynomial at z. This gives a linear test in z for the direction part. A remaining quadratic splitting condition and the missing directions of the first two colors are serious obstacles. In particular the first two colors need offsets beyond the two quotient coordinates. The computation alone does not give a construction. I also considered a one-dimensional quotient with five-dimensional directions and a two-parameter family of planes. I have no recovery map there.
