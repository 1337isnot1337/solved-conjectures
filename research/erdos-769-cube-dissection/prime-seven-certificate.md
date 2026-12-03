# All sufficiently large multiples of seven below the proposed dimension-six cutoff

Every multiple of seven at least 45,948 occurs as the number of cubes in a dissection of the six-dimensional cube. In particular, every multiple of seven at or above the proposed cutoff $6^6=46{,}656$ is attainable. The least count in the certificates is 44,632. The other six residue classes modulo seven remain to be covered at the proposed cutoff. [Erdős's question](https://www.erdosproblems.com/769) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1225)

## The nine dissections

Each row dissects the integer board of side seven. The entries in the last four columns are tile multiplicities. The complete placements are encoded in the [certificate and exact checker](verify_prime_seven.py).

| Count modulo 63 | Count | Side 1 | Side 2 | Side 3 | Side 4 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 44,667 | 44,037 | 585 | 44 | 1 |
| 7 | 44,863 | 44,215 | 605 | 42 | 1 |
| 14 | 46,004 | 45,448 | 506 | 49 | 1 |
| 21 | 44,877 | 44,282 | 547 | 47 | 1 |
| 28 | 44,632 | 44,012 | 574 | 45 | 1 |
| 35 | 44,765 | 44,126 | 595 | 43 | 1 |
| 42 | 45,276 | 44,624 | 610 | 41 | 1 |
| 49 | 45,094 | 44,513 | 532 | 48 | 1 |
| 56 | 44,723 | 44,115 | 561 | 46 | 1 |

A finite list of base-three codes specifies all the large cubes in each row. Read a code from its least significant digit through its sixth digit, padding with leading zeros. Replace the digits 0, 1, 2 by lower coordinates 0, 4, 2 respectively. Code zero specifies the side-four cube. The other codes specify side-three cubes.

For the side-two cubes, assign each coordinate one of the three types left, right or middle. Left starts at 0 and right starts at 5. Middle starts at either 2 or 3. For each of the $3^6$ type vectors in lexicographic order, take the first placement, also in lexicographic order, whose interior is disjoint from every cube already placed. Skip a type vector if neither its fixed nor its variable choices admit a placement. Fill each remaining unit cell with a unit cube. Reinterpreting closed cubes with disjoint interiors as unions of half-open unit cells makes all checks finite integer comparisons. Running the checker with ordinary Python verifies containment, disjointness, coverage, multiplicities and residues for every row.

The search that found the large placements used the faces of the Boolean six-cube. In one coordinate the side-three intervals beginning at 0 and 4 are disjoint, while the one beginning at 2 meets the interiors of both. Thus two of these side-three boxes have disjoint interiors precisely when the Boolean faces given by their fixed left and right signs are disjoint. This lets a search replace several corner placements by one box with a middle interval. The listed certificates suffice to reproduce the result without running that search.

## Filling each progression

Cutting one tile in half in every direction replaces it with 64 tiles. This adds 63 to the count. Given a multiple of seven, select the row of the same residue modulo 63. Every count at least that row's initial count is attainable in that residue. The largest integer one step of 63 before a listed initial count is $46{,}004-63=45{,}941$. The next multiple of seven is 45,948. Rescaling the outer side from seven to one gives the required dissections.
