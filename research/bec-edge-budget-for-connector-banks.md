# Edge budgets instead of connector counts in BEC bank packing

**Scope:** Exact-product partial theorem for targets with the attached-island cut, core and interface bounds. Arbitrary capped source. Direct written self-audit only; no independent mathematical review, formal verification or priority claim. Unrestricted BEC remains open.

## Aggregate the bank-induced forbidden board

Use the [mixed bank and linked-piece model](bec-banked-saturated-hubs-and-linked-pieces.md), with p ordered nonconnector pieces, q banks, and direct-link parameters wⱼᵢ,Dᵢ,Rᵢ,qⱼ,Qᵢ. Let S be the union of the banks, put Eᵢ=e_F(S,Vᵢ), and let Uᵢ be the maximum number of bank neighbors of a single vertex in Vᵢ. Define the integer slot budget
~~~math
 K_i=48D_i+\lfloor32E_i/b\rfloor,\qquad K=\max_i K_i.
~~~
Assume p+q≤a/4, K≤b/128, Uᵢ+Rᵢ≤b/64, and |Vᵢ|≤b+1−Kᵢ. As before require max over Dᵢ>0 of (Qᵢ/Dᵢ) log(2p)=o(b), with the empty case vacuous. Then I is prepackable for arbitrary capped H. When many connector vertices each send few edges, the new cost Eᵢ/b can be much smaller than the previous number of distinct connectors mᵢ. Unlike the preceding method, no labels are trimmed merely for having a bank neighbor.

## Proof

Prepack the banks from q disjoint equitable classes. For each bank vertex v let x_v be its fixed source preimage. Before assigning any nonconnector piece choose its reserved independent source set Cᵢ of order b+1, using as before at least 3a/4 candidate classes. The weight of an available set C for bank conflicts is
~~~math
 \sum_{v\in S}d_F(v,V_i)|N_H(x_v)\cap C|.
~~~
Its sum over available classes is at most a Eᵢ; its value bounds the number of forbidden bank entries for C by counting every source-target conflict, possibly with multiplicity. The other weight, the sum over j<i of wⱼᵢ e_H(C,Cⱼ), has total at most a(b+1)Dᵢ. At most a/4 classes violate the threshold 4Eᵢ for the first weight and at most a/4 violate 4(b+1)Dᵢ for the other. If a threshold is zero the corresponding loss is zero. Fix a class meeting both. Reserve the whole class; do not delete any of it at this point.

Run the stopped helper process. For piece i abort if the contributions from earlier helpers exceed bDᵢ; no abort can occur for Dᵢ=0. Otherwise its current board, accounting for both banks and earlier nonconnector pieces, has at most 4Eᵢ+4(b+1)Dᵢ+bDᵢ≤4Eᵢ+6bDᵢ forbidden entries. At threshold b/8, the number of bad rows and the number of bad columns are each at most Kᵢ. Give each bad column a uniform helper from unused, unreserved labels that are legal against every earlier assignment, independent of current helpers, have at most one neighbor in Cᵢ and at most 100qᵢ neighbors in each future linked class.

Legality at a fixed column costs at most a(Uᵢ+Rᵢ), not a times the number of bank connectors touching Vᵢ. Current helpers and their neighborhoods plus previously used helper labels cost at most (a+1)K+pK≤(5/4)(a+1)K. The reserved set, current-class restriction and future-class restriction cost at most n/4, n/2 and n/100, respectively. Since n≥(a+1)b, the combined bound is below 4n/5 under the hypotheses, guaranteeing at least n/5 candidates in every history before an abort.

For fixed future i, pad earlier piece j to Kⱼ slots, use zero increments for dummy draws and after abort, and count helper contribution as in the stopped random-helper proof. Every real contribution has conditional mean at most 5wⱼᵢ and maximum at most 100Qᵢ. For positive Dᵢ, the conditional chord bound gives exponential drift numerator at most 5(e−1) times the sum of wⱼᵢKⱼ, hence at most 5(e−1)KDᵢ≤bDᵢ/2. This gives first-abort probability at most exp(−bDᵢ/(200Qᵢ)). The probability of any abort tends to zero by the logarithmic hypothesis.

When d helpers have been assigned, the previously marked bad rows and the current helpers' neighbors cost at most Kᵢ+d labels in total. At least b+1−Kᵢ−d survive, enough for the remaining columns. Use the usual greedy or square Hall alternative: if the number of columns exceeds the surviving pool size minus b/8, it exceeds b+1−2K−b/8>b/4, and the two defect bounds b/8 imply a perfect matching. This matching and the helper assignments create no conflicts within a piece or with prior assignments. It follows that a full legal prepack exists. Apply it to the maximally augmented source in the [attached-island transfer](https://github.com/1337isnot1337/solved-conjectures/blob/08adbaf56cba3cd8a2dd39be1e813eb679cfc16e/results/bec-matched-triangle-factors/ATTACHED-DENSE-ISLANDS.md).

## Equality with a matching to almost b saturated bank vertices per piece

Take even a=b, n=b²+2b, r=floor(b^(3/5)) and s=128. For each i take a bank clique Bᵢ of size b and a nonconnector clique Lᵢ of size b+1−s. Join every vertex of Lᵢ to a different vertex of Bᵢ. Each contacted bank vertex is saturated: its total degree is b−1+1=b. Join successive L pieces in a cycle by perfect matchings. Then p=q=r, Eᵢ=mᵢ=b+1−s, Uᵢ=1, Dᵢ,Rᵢ≤2 and Qᵢ/Dᵢ≤2 when Dᵢ>0. Thus Kᵢ≤128 and the new clique size bound holds. The preceding mixed-bank theorem cannot certify the given decomposition in any order, since its individual connector count mᵢ is nearly b for every L piece; here the edge budget divided by b is less than one.

Attach every large-piece vertex to h=s−3 distinct core vertices with shifted injections and attach no bank vertices. Every large vertex then has degree (b−s)+1+2+h=b; all bank vertices respect b. Use the earlier regular circulant core with degree the largest even integer at most b−h. Its core degree is at least b/2 and the centered spectral bound yields sparse neighborhoods. The island union has L=r(2b+1−s)=O(b^(8/5)), and the normalized centered upper-cut error carries over as O(log²n sqrt(log n/b)+L log⁴n/n)=o(log⁻² n). Each core–island cut degree is at most h=o(b). An a-regular source realizes degree-product equality n+1; all capped sources pack against this target.

## Audit

The key distinction is between the total bank-created board entries and the number of prior bank assignments that can forbid a fixed helper position. They are controlled respectively by Eᵢ and Uᵢ. The stopped-process slot budget must include bank-created bad columns even in pieces with Dᵢ=0, so the future drift uses Kⱼ, not Dⱼ. Checked the zero case, exact degrees and defect accounting. The proof keeps the specified decomposition and all transfer requirements; no unrestricted or priority claim is made.
