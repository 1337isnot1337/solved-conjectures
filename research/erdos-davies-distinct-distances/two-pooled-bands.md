# Two narrow pooled bands leave at most two pin states

**Partial result** for [Erdős–Davies #657](https://www.erdosproblems.com/657), [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This treats the two-band case left over by the [one-interval trimming lemma](trimmed-pooled-variance.md).

Let $`A,Q_+,Q_-`$ each have $`m`$ points in $`\rho`$-balls around $`w,R_\theta w,R_{-\theta}w`$, respectively, with $`|w|=1`$, $`\pi/4\le\theta\le\pi/2`$, and $`\rho`$ smaller than an absolute constant. Assume each pin in $`A`$ sees $`2m`$ distinct squared distances to $`Q=Q_+\cup Q_-`$, and the pooled list over all pins has $`2m+E`$ labels. Put $`\epsilon=E/(2m)`$. Suppose at least $`2m(1-\eta)`$ labels in one row $`p_0`$ lie in two intervals of width at most $`W>0`$, with $`\epsilon+\eta\le1/64`$.

**Conclusion.** $`A`$ is covered by at most two disks of radius $`CW`$. For well-separated bands the possible states are identity and a simultaneous swap of branches. If either receiver branch supplies more than $`4m(\epsilon+\eta)`$ reference entries in *each* band, only the identity state is possible and one disk suffices.

## 1. Recover translations separately along both chord directions

If the interval centers have separation $`g\le10W`$, the one-interval lemma applies with an interval of width at most $`11W`$; the first assertion already follows from its bound on the full pin diameter. Hence assume $`g>10W`$.

Write $`e=2m(\epsilon+\eta)`$. A row can have at most $`e`$ labels outside the two given bands, by counting the entire list outside them against the reference row. In each receiver branch there is a point $`q`$ good for both $`p`$ and $`p_0`$, because at most $`2e<m`$ points are bad in one of these rows. For those two witnesses,
```math
 |(p-p_0)\cdot(p+p_0-2q)|=|d(p,q)-d(p_0,q)|\le g+W,\qquad d(p,q)=|p-q|^2 .
```
The two coefficient vectors are $`O(\rho)`$ from $`2(w-R_{\pm\theta}w)`$, which have determinant bounded away from zero. Thus $`|p-p_0|=O(g+W)`$ for every pin. For any two receivers $`q,q'`$ within the same branch the change in squared distance from $`p_0`$ to $`p`$ differs by at most
```math
 2|(p-p_0)\cdot(q-q')|=O(\rho(g+W)).
```
In particular, for small enough absolute $`\rho`$, this bound is less than $`g/5`$.

## 2. Reference classes can only stay or move together

Partition the reference-good receivers into up to four classes by (branch, reference band). Call a class supported if it has more than $`2e`$ members. Each branch has at least one supported class: the reference has at most $`e`$ bad receivers, so one class in a branch has at least $`(m-e)/2>2e`$.

For any given pin, all its good entries from a supported class must hit the same new band. Otherwise two distances whose reference separation is at most $`W`$ are now separated by at least $`g-W`$, violating the bound on changes within a branch. Each supported class has at least one good receiver for the pin. If both classes of a branch are supported, their destination bands must be distinct and in the same order (differences between reference bands exceed $`g-W`$, and within-branch changes differ by less than $`g/5`$). Thus both classes of such a branch stay.

If precisely one class of a branch is supported, its size is at least $`m-3e`$, as at most $`2e`$ branch members are unsupported reference-good and at most $`e`$ are reference-bad. If this large class changes bands, moving from low to high or high to low, it changes the low-band count by at least $`m-4e`$ in that direction, before exceptions. At most $`4e`$ receivers are in unsupported reference-good classes overall, since each branch has at most one unsupported class. Another at most $`2e`$ receivers are bad in the reference or current row. So unless the other branch compensates by a large class moving in the opposite direction, the magnitude of the low-band count change exceeds $`m-10e>E`$. This is impossible: reference and current rows have the same size and differ by at most $`E`$ labels in each direction. The only choices are therefore no moves, or two opposite moves when both branches each have a single supported class in different reference bands.

## 3. An exact comparison removes the band-gap error within each state

Take pins $`p,p'`$ in the same state. In each receiver branch choose one supported class. Since the class has more than $`2e`$ entries, some receiver in it is good for both $`p,p'`$. By the state agreement the two squared distances hit the *same* band, so their difference is at most $`W`$. Using the same two-chord determinant from Section 1, now with coefficients $`p+p'-2q`$, gives $`|p-p'|\le CW`$. This eliminates the $`O(\rho g)`$ error from estimating the initial translations. One representative of each nonempty state is a center for a disk of radius $`CW`$.

## Scope

The estimate does not show that real cross palettes concentrate in at most two bands. Also it does not turn the binary geometric recursion into a lower bound on the number of exact labels: labels might be reused between distinct subcluster pairs. It says that *if* a two-band pooled row is found, rare receivers cannot make a third pin cluster or broaden either state from $`W`$ to the much larger band gap. This is not a solution to #657.

The [rational checker](verify_two_pooled_bands.py) gives a sharpness example for the number of states. Reflect a pin and both receivers from one branch across the radial axis to make the second pin and opposite branch. For the displayed rational choices the entire six-point set has no isosceles triple, the two rows use exactly the same four lengths with opposite band assignments, and the widths can tend to zero while the pins remain separated.
