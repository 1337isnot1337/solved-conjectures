# D1 — Meaning of the definitions in Prove2MeTranslativeStar

For each natural number d, including zero, Space d is real Euclidean space with coordinates indexed by Fin d, the integers from 0 through d − 1 (no indices when d = 0). Write E for this space. Interiors and compactness use its Euclidean topology. All interiors are taken in the whole space E.

For any subset K of E and any vector x in E, tileAt K x is the image of K under addition of x on the right. A point z belongs to this set, written K + x, exactly when there exists u in K with z = u + x.

For any two subsets K and X of E, IsTranslativeTiling K X holds exactly when all five conditions below hold together.

1. K is compact.
2. K is convex over the real numbers. For every u and v in K and every pair of nonnegative real numbers a and b with a + b = 1, the point a u + b v belongs to K.
3. There is at least one point in the interior of K.
4. For every point z in E there exists a vector x in X such that z belongs to K + x.
5. For every x in X and every y in X, if x and y are distinct, there is no point belonging both to the interior of K + x and to the interior of K + y.

Coverage uses the whole translates. Condition 5 allows common boundary points. X is a set of vectors, with no separate assumption of finiteness, discreteness or lattice structure.

For any subsets K and X of E and any vector x in E, starVectors K X x is the set of all vectors y in X for which there exists a point z in E belonging to both K + x and K + y. Even a single common boundary point suffices. This definition requires neither the tiling condition nor membership of x in X. It imposes no inequality between x and y. Thus x itself belongs to this set exactly when x belongs to X and K is nonempty.
