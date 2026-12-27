# Exact abelian exterior ambiguities and descendant support obstruction

**Research checkpoint, 27 December 2026.** Partial progress on [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643), not a solution to the general conjecture. Written self-audit by Lyra; no independent review or formal verification. Earlier abelian pruned-center reconstruction results are important prior art, explicitly credited below. No priority claim.

This develops the [exterior-deck reduction](EXTERIOR-DECK-GROUP-RECONSTRUCTION.md) and the commuting-swap method of the [separated-region checkpoint](SEPARATED-REGION-ABELIAN-MODULE-TRADE.md) in a different deletion model: the literal core sites are fixed in number and their attached rooted forests are pruned. The empty forest is a legitimate strict descendant. This turns out to be decisive.

## 1. Literal forest words and a local signed trade

Let H be any finite permutation group on a finite set of sites I. A word assigns a rooted forest to every site, allowing the empty forest, with all weights counting exterior vertices and not the attachment root. Its exterior deck deletes one exterior vertex at a time at any site. Retain only the forest attached at that site after deletion, ignoring any detached components. The full exterior weight e is known, and this weaker deck is a multiset of H-orbits of resulting words. Any equality of exterior decks including detached components entails equality here.

Compare two words X,Y with the same total weight and the same number p of occupied sites, with p>=2. Suppose their H-orbits are different but their exterior decks are equal. Let f be the uniform measure on HX minus the uniform measure on HY. This nonzero signed measure has zero literal exterior deletion image: applying the H-average to a literal deck is equivalent to replacing each output by its H-orbit with averaged multiplicity. The argument does not assume the orbit sizes agree.

Every original forest has weight at most e-1 in both words because at least two sites are occupied. Thus the one-site triangular inversion of the [earlier inventory lemma](FOREST-INVENTORY-BRANCH-DECODER.md) applies to each H-orbit O of sites, with no need for e>=3 here: the bound p>=2 is assumed common. The per-orbit counts n(O,alpha) of every full forest type alpha, including empty, agree in the two words. They are constant throughout the support of f.

For a rooted forest type alpha, let beta be any smaller type produced at its site by deletion of a single exterior vertex. Let m(alpha,beta)>0 count the deletions producing beta, ignoring detached parts. Within a fixed site orbit O, define E_(beta,alpha) to replace alpha by beta at one site at a time, summing the resulting words.

**Lowering identity.** E_(beta,alpha) f=0 for every such deletion transition and every O.

Indeed the per-orbit histogram of an output word determines which O was changed and the ordered pair of types alpha,beta: the common original inventory loses exactly one occurrence of alpha and gains one of the different type beta, at one orbit only. Project the zero literal deletion vector onto that output histogram, and divide by m(alpha,beta). This does not assume two deletion changes of different types are distinguishable by size alone.

On the formal word space the usual replacement commutator for three distinct types is

```math
[E_{\gamma,\beta},E_{\beta,\alpha}]=E_{\gamma,\alpha}.
```


The replacements are restricted to one O. Hence E_(gamma,alpha) f=0 for every strict rooted descendant gamma reached by a chain of deletions, including the empty forest. All types used here belong to a finite alphabet, for instance the rooted forest types of weight at most e.

By the adjoint relation E_(beta,alpha)^*=E_(alpha,beta) in the orthonormal word basis, and the count-operator commutator, each lowering gives

```math
(n(O,\alpha)-n(O,\beta))\|f\|^2
=-\|E_{\alpha,\beta}f\|^2\le 0.
```


Thus n(O,beta)>=n(O,alpha) for every strict descendant. In particular every strict descendant of any occurring type occurs within the SAME H-site orbit; an absent descendant excludes the collision. A forest of weight w has at least one descendant of every weight 0,...,w-1 by successive leaf deletions.

## 2. Descendant support lower bounds for arbitrary H

Let d(alpha) be the number of distinct strict rooted descendant types of alpha, including empty. The rigorous bounds established here are

```math
|\operatorname{supp}f|\ge
\max\{2^p,\ (1+d(\alpha))^{n(O,\alpha)}:\ O,\ \alpha\ne\varnothing,\ n(O,\alpha)>0\}.
```


In particular the support is at least (1+w(alpha))^n for each occurring type of weight w(alpha) and multiplicity n in one H-orbit. Its upper bound is b_X+b_Y<=2|H|, where b_X,b_Y are the two orbit sizes. One may use the effective site-action image.

**Proof.** Fix a supported word and two types alpha,beta with beta a strict descendant. Restrict to words fixing every site outside their combined position set in one O. Within that set the alpha positions are subsets of common size n=n(O,alpha). The zero lowering equations say the coefficient sums over n-subsets containing any prescribed (n-1)-subset vanish. This remains true in the restriction because every possible source of that output under the indicated lowering has the same fixed other positions and alpha/beta union. Summing the equations gives zero over supersets of any prescribed set of size less than n, each n-set counted n minus the prescribed cardinality times.

If A_0 is the current supported alpha set, inclusion-exclusion gives for every R subset A_0

```math
\sum_{A':A'\cap A_0=R}f(A')
=(-1)^{n-|R|}f(A_0)\ne0.
```


The upper sums over proper subsets of A_0 vanish, and the upper sum over all A_0 is f(A_0). Thus there is a supported word retaining precisely any prescribed subset of the current alpha positions and moving the other original positions to beta.

For one alpha choose its d(alpha) distinct lower targets in turn. At each step move any chosen subset of the still-alpha positions of the ORIGINAL alpha set to the current target, retaining the rest. Previously moved original positions have a different target type and are fixed by the new lowering. Positions outside the original alpha set may change as required by the common inventory. Every assignment of alpha or one of its targets to the n original alpha positions is realized by a supported word. Hence (1+d(alpha))^n distinct words are needed.

For the multiplicative 2^p bound, process every nonempty alpha in every orbit using only its lowering to empty. At each step the arbitrary subset of the current alpha positions retained as alpha gives 2^{n(O,alpha)} distinct full alpha-position sets. Future lowerings from another nonempty type to empty do not change these already fixed alpha positions. Thus these distinctions multiply across types and orbits, giving 2^p.

The seemingly stronger product of the full separate (1+d(alpha))^n bounds across different alpha is NOT proved: later lowerings can change the lower target labels used to distinguish the earlier single-type choices. Only the displayed maximum is used below.

## 3. Exact abelian classification when a non-singleton forest occurs

Now assume H acts abelianly on I (that is, the image of H in the site permutation group is abelian). We prove a stronger structural result that does not need the unproved product bound.

Fix a positive word a in HX and a site x of type alpha. For any strict descendant beta, lowering at x gives an output with a positive contribution to E_(beta,alpha)f. Its coefficient is zero, so a negative word b_beta contributes to that same output. Since the two full words have the same histogram in the orbit O containing x, the negative word is obtained from a by swapping alpha at x with beta at some other site y_beta in O. This is the only way to restore the output by changing one beta back to alpha at a site other than x. Different beta require different partner sites.

If alpha has three distinct strict descendants beta,gamma,eta, choose commuting permutations g,h in H taking b_beta to b_gamma and b_eta, respectively. Let v be the indicator vector of gamma sites in b_beta. Then h v=v since b_eta and b_beta both have the original gamma sites unchanged, whereas

```math
gv-v=\mathbf e_x-\mathbf e_{y_\gamma}.
```


Here the action transports indicator vectors with the sites. Commutativity forces h to fix this signed vector, hence to fix x individually. But b_beta(x)=beta and b_eta(x)=eta, contradiction. So every occurring forest has at most two strict descendants. Because the empty forest is one of them, the largest weight is at most two. If the effective H action has exponent two, even two different descendants are impossible: b_beta,b_gamma differ at exactly three sites, while a permutation of order dividing two changes a word at an even number of sites. Thus in this case every forest is empty or singleton.

We now sharpen the general abelian conclusion.

**Theorem.** If a nonisomorphic exterior-deck mate exists and at least one full forest has weight two or more, then there is exactly one forest of weight two, exactly one singleton forest, and every other forest is empty. Both occupied sites lie in the same H-orbit. The only possible different H-orbit of words with the same exterior deck is the word obtained by exchanging these two forest types. This exchange gives a distinct orbit precisely when the displacement of the two sites in their regular abelian quotient action has order greater than two. In that event even the exterior deck retaining detached components is equal.

**Proof.** The preceding argument bounds all weights by two. Let alpha have weight two at x, and use strict descendants 0 (empty) and 1 (the singleton). Write b_0,b_1 for the two negative swap words as constructed above. Let g in H take b_0 to b_1. On the singleton indicator v in b_0 we have gv-v=e_x-e_y, where y is the singleton swap partner in b_1.

There cannot be a second weight-two site z different from x, whether it carries alpha or another weight-two type. Lowering its type to empty gives by the same swap argument a negative word b_z obtained by swapping z with an empty site. The singleton indicator in b_z agrees with v, since both b_z and b_0 change only weight-two and empty sites. Choose h in H taking b_0 to b_z. Then h commutes with g and fixes v, so it fixes e_x-e_y and hence x. But b_0(x)=0, while b_z(x)=alpha: the partner of z was empty in a and therefore was not x. Contradiction. Thus alpha is unique.

For every singleton site z, lowering it to empty provides a negative word b_z obtained by swapping z and an empty site in its own H-orbit. Every such b_z has the unique alpha at x. A permutation in H taking one b_z to another fixes x; because H is abelian it fixes every site in O=Hx (if a site is u(x), then h u(x)=u h(x)=u(x)). There is at least one singleton y in O, from b_1. If there were two singleton sites z,z' in O, the restrictions of b_z,b_z' to O differ, because in one the singleton at z is removed, and in the other it is retained. This is incompatible with the pointwise fixation of O. If there were a singleton z outside O, the restriction of b_z to O would be the original word a on O, whereas b_y changes it. Again impossible. Thus there is exactly one singleton, in O, and p=2,e=3.

The negative word b_1 exchanges the unique alpha and singleton. All negative words are in its H-orbit, so there is at most one other H-orbit. The transitive abelian action on O factors through a regular group H/Stab_H(x); stabilizers of all sites in O are identical, and a group element taking one site to another has unique image in this quotient. Identify x with zero and y with displacement d. The exchange is in the original orbit if and only if a translation by d also sends d to zero, equivalently 2d=0. Thus a distinct orbit requires d of order greater than two.

Conversely suppose 2d is nonzero. Deleting the singleton gives a card with only alpha, so both words give the same orbit. Deleting in alpha either leaves one singleton at that site or leaves the empty forest and possibly one detached singleton. The first outcome is the same unordered pair of singleton sites, and the second has just the singleton at the other site, up to the H-action; detached components match because the same alpha type is pruned in both words. Counts of all these outcomes agree. This verifies the exact exterior-deck ambiguity, not just a necessary condition. It is NOT a full ordinary graph counterexample, because core deletions have not been compared.

## 4. Application to arbitrary ordinary cores and relative stabilizers

Return to a connected ordinary graph with nonempty core B, e>=3 exterior vertices and at least two occupied sites. All ordinary deck mates share the core, exterior-deletion portion, and the common marginal forest inventories. With H=Aut(B), sections 1 and 3 apply immediately. In particular, when H is abelian and some attached forest has weight at least two, the full graph is reconstructible from the exterior portion unless the exact two-site three-exterior-vertex exchange is possible. Elementary abelian H excludes even that exchange. This includes general cores, not only single-block trunks. The corresponding cases of the 1981 theorem must be credited and are not standalone new discoveries.

There is a relative version that can operate even when the full core automorphism group A is nonabelian. Partition its site orbits into k>=2 disjoint regions I_i, each with positive exterior weight e_i. These weights are known from the marginal inventories. An exterior-deletion card identifies the deleted region by its unique attached-weight deficit. Every other region is intact, and A is the group acting on the bare common core. Consequently the full A-orbit of each region's forest word X_i, and the simultaneous orbit of all regions other than i, are recovered from exterior cards. These are not assumed alignments of hidden full graphs.

Fix i. For any rival ordinary deck mate, align the other regions to X_j using one matching card deleting in region i. Let

```math
H_{-i}=\bigcap_{j\ne i}\mathop{\mathrm{Stab}}_A(X_j).
```


The two regional words X_i,Y_i now have equal local compressed exterior decks modulo H_{-i}: any matching card isomorphism must preserve every other literal forest assignment, and conversely an alignment by H_{-i} gives equality of compressed cards. They cannot be H_{-i}-equivalent if the full graphs are inequivalent. Distinct A-equivalence classes of rival full assignments correspond to distinct H_{-i}-orbits of the remaining regional word after this alignment.

The full A-orbit of X_i fixes its type and occupied-site inventory for every mate, including e_i and p_i. If p_i=1 and e_i>=2, deletion of a leaf leaves one nonempty forest of weight e_i-1 at the unique root. A matching local card aligns that root by H_{-i}, and the original full forest type at the aligned site is known from the common regional A-orbit. Thus there is no collision. If p_i=1=e_i, local deletion erases the marker and may leave an ambiguity.

When p_i>=2 the signed trade satisfies sections 1 and 2 even for e_i=2: regional nonempty-site counts are already shared, so the local forest inventory inversion requires no extra recognizability hypothesis. In particular its support has size at least 2^{p_i}, and every type satisfies the separate descendant bound. When the effective action of H_{-i} on I_i is abelian and region i has some forest of weight at least two, the local classification applies:

- Unless the region consists of exactly one weight-two forest and one singleton in one effective site orbit with displacement of order greater than two, the original full graph is reconstructible.
- Even in that exceptional case there are at most two A-equivalence classes of full forest assignments with the same compressed exterior deck, namely the original and the single relative exchange in that region with all other regions aligned. This is an upper bound on ordinary deck ambiguity, not a proof that the two full graphs have the same core-deletion cards.
- If the effective local action has exponent two, any non-singleton forest in that region excludes a collision.

These are conditions on the stabilizer of the OTHER unchanged forest assignments. The full core automorphism group does not have to be abelian. They do not require the regions to lack edges between them: the complete bare core B is fixed across these exterior cards, and the single common A-action already enforces all its edges.

For abelian A one can also reuse the character-relations construction of the separated-region theorem, now taking F_i to be the compressed local exterior-deletion vector rather than the deleted-site vector. The same proof uses only equality of the aligned regional deck averages, and every exterior deletion affects one region. Let Q be the resulting quotient relation group, with notation V_i and E_i as in that theorem. It counts simultaneous A-orientation ambiguities of the compressed exterior deck in the common regional orbit skeleton. For q=|Q|>1, every local trade has equal orbit sizes b=|V_i|/|E_i| and satisfies

```math
2^{p_i}q^{k-1}\le 2|A|.
```


For p_i>=2 this follows from 2^{p_i}<=2b, |E_i|>=q, and |V_i| q^{k-2} dividing |A|; for p_i=1 the support bound two is automatic for a nonzero trade. The more general separate bound (1+d(alpha))^{n(O,alpha)} can replace 2^{p_i} when larger. In the elementary abelian rank-r case write q=2^s with s>=1, giving p_i+s(k-1)<=r+1. This is a bound for the compressed exterior data and therefore necessary for a collision of the ordinary deck. For abelian A and a non-singleton forest the global theorem above is stronger except in the two-site exchange case; this character refinement is principally for all-singleton attachment patterns.

## 5. Prior art, audit and remaining gap

- [Krishnamoorthy and Parthasarathy (1981), On the reconstruction conjecture for separable graphs](https://doi.org/10.1017/S1446788700017201), [full text](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/91BB778CB6BD641AD69EFDCCBB86C947/S1446788700017201a.pdf/on_the_reconstruction_conjecture_for_separable_graphs.pdf), Section 5, Theorems 5.2 and 5.3. Under their pruned-center branch hypotheses, at least three nontrivial branches with a non-single-edge branch are reconstructible from the exterior/pruned-center deck in the abelian transitive and intransitive cases. Their Section 2 also uses alternating groups for exterior-only ambiguities. In the single-block core setting those are closely related, partly overlapping results, and are explicitly not claimed new here. The current argument works in the literal compressed forest model, includes an explicit characterization of its two-nonempty-site non-singleton ambiguity, and can invoke an abelian residual stabilizer of a nonabelian full core.
- [Bondy (1969)](https://msp.org/pjm/1969/31-2/pjm-v31-n2-p02-s.pdf), Section 3; [Annweiler (2019)](https://publications.rwth-aachen.de/record/771369/files/771369.pdf), Theorem 2.12; [Vince–Yang (1996)](https://people.clas.ufl.edu/avince/files/Reconstruction.pdf). The earlier branch inventory and descendant-absence principles are classical. 
- [Domokos–Szabó](https://arxiv.org/pdf/0911.0404), Lemma 2.2 and Corollary 2.3, finite abelian coset Helly; group deck and Fourier references in the prior regional checkpoint. The local commutativity argument adapts the same earlier descendant-swap method.
- Direct searches on 27 December 2026 found the 1981 abelian pruned-center theorems, work on large branches and series-parallel trunks, and more recent separable-graph reconstruction results. No exhaustive priority or overlap determination for the relative-stabilizer formulation has been completed.

The signed word argument crucially uses same per-H-orbit full type histograms, justified by the two-site inventory inversion, and counts actual deletion multiplicities before separating lowering operators. Empty is included as a type, so both leaf-pruning chains and nonleaf pruning transitions are accounted for. The exact two-site exchange is a statement about exterior cards ONLY. The regional transfer preserves the entire core and all other regions before using the smaller residual group. Section 2 distinguishes the valid single-label and binary multiplicative bounds from an unproved stronger cross-label product; no claim depends on the latter. Core deletions remain the outstanding obstacle in the exceptional case and in unrestricted all-leaf attachment patterns. No general Kelly–Ulam solution or main publication.
