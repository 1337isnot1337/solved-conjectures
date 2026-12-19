# Polynomially many spanning BEC banks via reciprocal dominance

**Scope:** Exact-product packing for arbitrary balanced-cap sources and the stated host decomposition and transfer conditions. All banks and later pieces may have full order, with fully spanning bank matchings and no clean columns. Direct written self-audit only. No independent mathematical review, formal verification or priority claim. Unrestricted BEC remains open.

## Improve the joint class selection

Use a=b, m=b+1, and the [arbitrary-source spanning-bank proof](bec-spanning-banks-arbitrary-source.md), including log n≪t≪b and the same target interface conditions. Replace its class count G=floor(a 3^(-q)) by G=floor(a/3), provided
~~~math
 q\sqrt{t/b}=o(1).
~~~
Retain p+sum Jᵢ≤G/8, dᵢ+q+Hᵢ≤t/16 and pq(t+q)/b=o(1), with Hᵢ and Jᵢ now computed using the larger G. The host theorem then allows q to grow as a power of b.

Fix a disjoint full equitable source classes. A vertex in one of them is extreme for a different full class if it has at least m−t neighbors in that class, as before. Each vertex is extreme for at most one class. For a full class C, let I(C) count extreme vertices in all the other full classes pointing to C, and let O(C) count vertices of C pointing to some other full class. Write O(C,D) for the number pointing from C to D and I(C,D) for the number of extreme vertices of D pointing to C.

Count red edges between the incoming extreme vertices for C and the outgoing extreme vertices of C. Every incoming vertex misses at most t vertices of C, so the count is at least I(C)(O(C)−t). An outgoing vertex of C pointing to D can use at most t edges outside D, by the degree cap. Its edges to incoming vertices inside D number at most I(C,D). The same edge count is therefore at most
~~~math
 t O(C)+\sum_D O(C,D)I(C,D).
~~~
Since sum_D I(C,D)=I(C), it follows that when I(C)>0,
~~~math
 O(C)-\max_D O(C,D)\le t+t O(C)/I(C).
~~~
This rules out a class having both many incoming extreme vertices and widely spread outgoing ones. It is the extra structural constraint on the forbidden class graph that was absent from the logarithmic estimate.

Put T=ceil(sqrt(tm)). If at least a/2 classes have I(C)≤T, choose any q such classes as banks. For each such bank, at most T/2 later classes contain two vertices extreme for it. Across all q banks at most qT/2+q=o(a) classes are either spoiled or themselves banks. There are at least G good later classes.

Otherwise at least a/2 classes have I(C)>T. For such a class, its outgoing extreme vertices are concentrated toward one other class up to at most t+tm/T=O(T) exceptions. Accordingly the set of bank classes forbidden for it, consisting of itself and classes receiving two or more of its extreme vertices, has size O(T): include the one concentration class and charge at least two exceptions to each other forbidden bank. The same bound holds if it has no outgoing vertices. Select q banks uniformly from the a full classes. For each high-incoming class the probability of meeting its forbidden set is O(qT/a)=o(1), by a union bound over the random selection. By expectation some selection leaves at least (1−o(1))a/2 good later classes, hence at least G. In both cases take exactly G good classes. Each has at most one extreme row for any selected bank, with no source codegree requirement.

## Finish with the earlier zero-slack repair

With these jointly selected banks and good classes, every remaining step of the preceding proof applies. Random bank permutations simultaneously give nonextreme rows a legal reserve, and at most G/8 good classes lose their protected extreme choices or have extreme collisions. That estimate uses pq(t+q)/b=o(1), not the former exponential value of G. Online class selection excludes at most G/8 classes by usage and helper contamination, and the two Markov counts on the original G classes each exclude at most G/4. The hard-row and bad-column repairs then fill every later piece at full size. Maximal source augmentation is allowed because the improved joint-selection result assumes only the degree cap. Thus the legal prepack feeds the [attached-island transfer](https://github.com/1337isnot1337/solved-conjectures/blob/08adbaf56cba3cd8a2dd39be1e813eb679cfc16e/results/bec-matched-triangle-factors/ATTACHED-DENSE-ISLANDS.md).

## Exact balanced host with polynomially many banks

Use the [spanning equality construction](bec-spanning-banks-low-codegree-source.md#exact-example-with-every-bank-matching-spanning), but take q=p=r=floor(b^(1/5)) and t=floor(b^(1/4)). All banks and all later pieces have size b+1, every bank-piece matching spans, and a designated column in each later piece has direct links to the designated columns of all other later pieces. The reverse degree and incidence conditions hold with dᵢ≤1 and λᵢ=r+1. Our G is of order b, so Hᵢ,Jᵢ=O(r), p+sum Jᵢ=O(r²)=o(b), and dᵢ+q+Hᵢ=o(t). Also q sqrt(t/b)=o(1) and pq(t+q)/b=o(1). The previous exponential G is zero for this growth of q. The new proof supplies an exact-threshold packing against every source within cap b.

The underlying target and core arithmetic is unchanged: n=b²+2b; the maximal interface degree is 2r+1=o(b); the exceptional size O(rb) is o(n/log⁶ n); the centered core norm is O(sqrt(b log n)); and both graph degree caps can be attained, for instance with a b-regular source. This is an exact-product host result with no interior slot or bank footprint deficit. It still has the attached-island core hypotheses and the sparse direct-touched-column condition.

## Audit

Incoming and outgoing counts refer to the same full equitable class and fixed extreme threshold. For an outgoing extreme row, edges to incoming vertices outside its dominant class are genuinely limited by its residual red degree; edges sharing the dominant class are counted separately. The selection averages only over source classes, not target labels. Reciprocal concentration is used to create a linear reservoir of later classes, and no independence of class survival events is assumed. No independent review or priority claim is made.
