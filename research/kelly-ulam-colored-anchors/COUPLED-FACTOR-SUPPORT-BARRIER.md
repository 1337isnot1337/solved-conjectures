# Kelly–Ulam: small coupled-factor vertex stabilizers cannot encode parity

**2026-12-17 · Issue #1643 · Restricted research result.** The [symmetric outer extension](SYMMETRIC-OUTER-EXTENSION.md) admits more than separate-factor vertex actions. Suppose E acts faithfully on a core, with port quotient A_t and port kernel a direct product M of nonabelian simple groups, all factor orbits strictly below half the central binomial coefficient as in that note. Use its symmetric extension W and assign each factor i the corresponding port support B_i.

For a vertex x let L=E_x, let H be its port image, and let I_x be the factors **not** contained in L. Suppose for each E-orbit representative x there is a set D_x of port letters with the following properties:

- D_x is preserved setwise by H, and H contains the alternating group on its complement.
- D_x contains every B_i with i in I_x.
- All these supports have size at most r, where 2r≤t−2 and t−r≥5. For each i in I_x, the order of its simple factor is strictly less than (t−|D_x|)!/2.

Then W acts on the original vertices, extends the given E action and lies in its 2-closure. Thus the graph cannot have even-only port action. This allows arbitrary correlations between the marked factors in a point stabilizer. The hypotheses are on the actual graph action and do not follow merely from small factor orbits.

## 1. Local identity arrows can be realized inside a point stabilizer

Fix x, abbreviate D=D_x and I=I_x, and let A_C be the alternating group supported on C=[t] minus D. Every q in A_C is in H, fixes all marked factors, and has trivial outer arrows there by the small-factor-support construction. Thus in the subgroup L_0 of L above A_C, the actual arrows on I are inner. In the fixed factor coordinates the tuple of these inner arrows is a homomorphism into the product of the simple groups on I. Let P be its image and N the image of L∩M. Then N is normal in P, and P/N is a homomorphic image of L_0/(L∩M)=A_C.

This image is trivial. Indeed every composition factor of a subgroup of the marked direct product has order at most the maximum order of a factor in that product. To see this, project a subgroup to the first factor; the image is a subgroup of that factor and the kernel is a subgroup of the remaining product. Induct on the number of factors, using the union of composition-factor lists in a short exact sequence. A quotient of the subgroup cannot introduce a new composition factor. Since A_C is simple and larger than each marked factor, the image cannot be isomorphic to A_C. For an empty marked set the conclusion is immediate.

Consequently a lift in L_0 of any given q in A_C can be corrected by an element of L∩M so that its arrows on all marked factors are the identity. Any other even lift of q with those identity arrows differs from it by a kernel element supported in unmarked factors. Every such factor is contained in L by the definition of I, so this other lift also fixes x.

## 2. Extend the actual transitive actions

Let U be the subgroup of W consisting of elements that fix D pointwise on the ports and have identity arrows on all factors in I. It is a subgroup because fixing D fixes each marked factor. The group L normalizes U: its port image preserves D, and it permutes the marked factors since it normalizes the vertex stabilizer in M. Conjugating identity arrows on this invariant set still gives identity arrows.

The preceding argument shows U∩E≤L. Also U contains a lift of a transposition outside D: that permutation fixes every marked factor and has trivial outer arrows there, and the symmetric pullback permits arbitrary independent representatives of the prescribed outer arrows. Choose the identity at every marked factor. Thus L U is a subgroup containing an odd lift and meeting E precisely in L. Inclusion identifies E/L with W/(L U), since E has index two and the new stabilizer meets both cosets. This is an extension of the original E action on Ex. Use the construction for each orbit, and on the port orbit use the natural symmetric action (equivalently take D a singleton and I empty).

## 3. Check mixed ordered pairs

Transport the supports and marked sets to each vertex by any even representative taking the chosen orbit representative there. These sets are well defined because its stabilizer preserves them. Conjugation shows that every element fixing the transported support pointwise with identity arrows on the corresponding marked factors fixes that vertex in the extended action.

Given any two vertices, there are two spare ports outside their support union. Its spare transposition fixes all marked factor labels of both vertices, with trivial outer arrows there; choose identity actual arrows on the union of the marked factors. This gives an odd lift in W fixing both vertices. Composing any odd w on the right with this odd pair fixer reproduces the action of w on the pair by an element of E. Thus W preserves the ordered-pair orbits of the given action. Every E-invariant graph is then W-invariant.

## Scope

For example, the criterion allows a point to couple a bounded number of factors with bounded supports and fixed simple types, so long as its projected stabilizer has a bounded support. As t grows the size inequality on the simple factors is then automatic. It is not an argument that every small-degree core satisfies these conditions. In particular it leaves open large support unions or point stabilizers with large nontrivial alternating images in marked-factor sections. The construction uses the classical [Gross–Kovács induced extension](https://archives.maths.anu.edu.au/people/Kovacs/K051.pdf) and the support extension in the preceding note. Motivated by the selector construction related to [Ivanov](https://arxiv.org/abs/2608.11930v1); no priority claim. Written self-audit only. Ordinary Kelly–Ulam remains open.
