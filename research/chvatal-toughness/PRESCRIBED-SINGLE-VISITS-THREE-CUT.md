# More prescribed single visits in a tough skeleton

**Scope.** Exact visit counts on a skeleton, and an integral lifting consequence for the stated port-restricted substitution model. This does not produce a once-only walk in arbitrary tough graphs or resolve Chvátal’s toughness conjecture. Written same-author audit; no independent review or priority claim.

**Theorem.** Let t≥3 be an integer and J a finite simple t-tough graph of order at least three. For every set A with
```text
|A| ≤ floor((3t−1)/2)
```
there is a closed spanning walk visiting A exactly once and all other vertices exactly twice. This increases the |A|≤t guarantee in the [earlier prescribed-visit theorem](PRESCRIBED-SINGLE-VISITS.md). The improvements are reservable Hall attachments, and the fact that two-component cuts impose no restriction in the attachment-tree condition.

## Reservable attachments

Write a=|A|, B=V(J) minus A, and H=J[B]. Suppose a<2t and |B|≥a. Then the edges between A and B contain a matching saturating A. More generally it may avoid any specified R⊂B with |R|≤2t−a and |B minus R|≥a. If a nonempty X⊂A violated Hall into B minus R, its outside neighborhood U would have |U|≤|X|−1. Delete (A minus X) together with R and U. Its size is at most a−1+|R|≤2t−1. At least one vertex survives in B minus (R∪U) by |B minus R|≥a, and no such survivor can reach X. Thus this cut contradicts t-toughness. Hall gives the matching. This simultaneous reservation bound is not a claim of disjoint matchings for arbitrary many A copies.

## Spanning tree with prescribed leaves

Assume J noncomplete and |B|≥a. Use a matching into B, with image E of size a. The graph H is connected since a<2t. By the [Ellingham–Nam–Voss degree-bounded tree theorem](https://doi.org/10.1002/jgt.10019), as used in the earlier proof, a spanning tree of H with maximum degree two on E and three elsewhere is available if
```text
c(H−S) ≤ |S minus E|+2     for every S⊂B.
```
For zero, one or **two** components this is automatic. With c≥3, toughness gives |S|+a≥tc, so |S minus E|≥tc−2a. Now
```text
tc−2a+2−c = (t−1)c−2a+2 ≥ 3(t−1)−(3t−1)+2 = 0.
```
Attach each vertex of A by its distinct matched edge. This is a subcubic spanning tree T of J in which every A label is a leaf.

Give each vertex target degree two on A and four on B, and subtract its tree degree. All residual demands are positive integers, between one and three, and their sum is even. The [full-fibre Tutte certificate](TUTTE-PADDING.md) gives a matching on residual clones: for a deletion leaving c≥2 original components, the residual demand on the deleted side is at least the number of deleted vertices, at least t c≥3c; the full-fibre Tutte requirement is at most 3c. A one-component survivor of order at least two has parity cost at most one, paid by any nonempty cut, and the empty cut owes zero by parity. A lone survivor has demand at most three; all other vertices pay at least one each, and the noncomplete t-tough J has order at least 2t+2 (delete all vertices except two nonadjacent ones). The empty survivor has no cost. Add the projected residual edges to T, giving connected even support and the exact visit counts.

## The case |B|<a

If J is complete the earlier cycle construction gives the desired counts for every A. If noncomplete, minimum degree is at least 2t: deleting all neighbors of a nonuniversal vertex separates it from a nonneighbor, and universal vertices have at least as large a degree. Here |V(J)|<2a≤3t−1, so Dirac supplies a Hamilton cycle in J. Also H has order at least three since |V(J)|≥2t+2 and a≤(3t−1)/2.

When t≥7, H is at least (t−a/2)-tough: if H−S has c≥2 components, |S|≥tc−a≥(t−a/2)c. The lower bound is at least (t+1)/4≥2, so use the [2-factor theorem of Enomoto, Jackson, Katerinis and Saito](https://doi.org/10.1002/jgt.3190090106). For t from three through six, `2t−a≥(|B|)/2`: it is enough that 2t−a≥(a−1)/2; for the four t values the respective largest allowed a are 4, 5, 7 and 8, and this inequality holds. Every H degree is at least 2t−a, so Dirac supplies a spanning cycle in H. In either case adding the factor in H to the spanning cycle of J gives the exact desired degrees and retains their connected support.

## Port substitution and the remaining cut

For the [port-restricted substitution](PROOF.md) over a t-tough J, suppose each block indexed by A admits a spanning terminal cover with one path, and each other block one with two paths. The walk above is a connected skeleton multigraph of degrees twice the respective path counts. The complete joins between port sets lift it to a Hamilton cycle in the assembly as in the original criterion. This allows an enlarged finite collection of prescribed one-path blocks; it is not a result for all blocks forced to use one path.

For a≤2t−1 with |B|≥a, the matching and residual proof still apply. For **c≥4**, the tree cut condition follows from (t−1)c−2a+2≥0, and c≤2 is automatic. The only potentially failing cut has exactly three surviving components, S⊆E, and |S|≥3t−a. Thus if there is a set R of size at most 2t−a meeting every such 3-component separator (and |B minus R|≥a), use the reservable matching to avoid R. This proves the larger-range conclusion in that additional class. We have not established that every skeleton admits such a reserve set or an attachment basis avoiding all the bad separators.

**Attribution and scope check.** Uses classical [Hall](https://doi.org/10.1112/jlms/s1-10.37.26), [Tutte](https://doi.org/10.1112/jlms/s1-22.2.162), [Dirac](https://doi.org/10.1112/plms/s3-2.1.69), Ellingham–Nam–Voss, the published 2-factor theorem, and the cited prior repository work. Earlier bounded-walk results, including [Ellingham–Zha](https://www.math.vanderbilt.edu/~mne/paper/ttw/b-eps.pdf), are not statements about these exact prescribed visits. The new threshold comes from avoiding the artificial restriction on two-component cuts. Bounded direct replays check the proof's inequalities and examples, not a computational proof or priority certification.
