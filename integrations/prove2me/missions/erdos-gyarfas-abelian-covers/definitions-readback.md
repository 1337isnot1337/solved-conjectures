The base edge list, interpreted as a set of ordered pairs of indices in {0,1,2,3,4}, consists of (0,4), (4,1), (0,2), (0,3), (1,2), (1,3), and (2,3).

For any two indices i,j in {0,1,2,3,4}, the base adjacency holds exactly when i ≠ j and either (i,j) or (j,i) belongs to the ordered-pair set {(0,4), (4,1), (0,2), (0,3), (1,2), (1,3), (2,3)}.

For any abelian group A written additively and any table w assigning an element of A to each ordered pair of indices from {0,1,2,3,4}, the antisymmetry predicate holds exactly when w(j,i) = −w(i,j) for every pair i,j, including i = j. In particular a diagonal value obeys w(i,i) + w(i,i) = 0.

For any abelian group A written additively, consider the simple undirected graph defined from the following table. The voltage table w assigns an element of A to every ordered pair of indices i,j from {0,1,2,3,4}, with w(j,i) = −w(i,j) for all i,j. The vertices are pairs (i,a) with i in {0,1,2,3,4} and a in A. Vertices (i,a) and (j,b) are adjacent exactly when i and j are distinct, their unordered pair is one of {0,4}, {4,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}, and b = a + w(i,j).
