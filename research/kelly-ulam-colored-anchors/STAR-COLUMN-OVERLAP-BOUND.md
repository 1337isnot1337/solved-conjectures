# Kelly–Ulam: controlling the missing-port determinant

**2026-12-18, #1643. Research only.** For the [unblown middle-layer pairs](UNBLOWN-SELECTOR-CORE-CARDS.md), the exact [ordinary smaller-deck formula](SMALLER-DECK-DETERMINANT.md) holds through r≤h²+h, where h=t/2. With consecutive loads and the existing all-orders choice of t, the [involution-number asymptotic](SMALLER-DECK-INVOLUTION-RATE.md) improves to

    D_r / binom(n,r) = (I_r/t^r) · (1+O(√r/t)),    1≤r≤t,

uniformly as n→∞. These are family-specific results, not an optimality or ordinary reconstruction claim.

## 1. Quadratic range of the underlying formula

Write C=binom(2h,h). For h≥6 the bare state degree is h²+h+2 and the bare port degree is C+1. Under at most h²+h deletions every surviving core vertex has degree at least two within the remaining core. A port still has degree above h²+h+2: it suffices that C>2h²+2h+1, which follows from C≥binom(2h,3). No port can become universal because it misses C state vertices before deletion. A state misses at least 2C−2−h² other states, also above h²+h. These bounds distinguish ports, states, and the universal marker in the 2-core as before.

At most floor(r/2) whole state fibers disappear. The connected Johnson exchange graph on h-subsets is edge-transitive under coordinate permutations and regular of degree h². [Watkins's vertex-connectivity theorem](https://doi.org/10.1016/S0021-9800(70)80005-9) therefore makes it h²-vertex-connected. Since floor((h²+h)/2)<h² for h≥6, its restriction to the remaining supports stays connected. A complementary pair also survives, since C/2>floor(r/2). The argument using both edges and nonedges then forces an even alignment whenever at most one port is missing and the residual loads are distinct. Other buckets have an odd symbol stabilizer and match exactly without such rigidity. This supplies all the hypotheses of the determinant-counting proof in the larger range. It also extends the pure-core overlap formula to that range.

## 2. Eliminate the starred column by an ordinary column sum

Let D_r^(0), D_r^(1) be the contributions to the unmatched count from cards with zero and one port deleted. Other buckets contribute zero. Define D_0^(0)=1, corresponding to the two distinct parents with no deletions. In any bucket with one missing port, the star column equals the sum of all ordinary columns:

    (1+z)^a = ∑_(y≥0) binom(a,y) z^(a−y),

using the zero-column convention for y>a. Expand the determinant in this column. Terms with a repeated y vanish. Every remaining term is, up to sign, a no-star determinant with the new residual load inserted into the sorted list. By the reflection proof in the [preceding note](SMALLER-DECK-INVOLUTION-RATE.md#1-exact-contribution-when-every-port-survives), this ordered determinant has nonnegative coefficients. Its product with the marker polynomial does as well. The coefficient of z^(r−k) has precisely the interpretation for an (r−1)-deletion no-port bucket: one less core vertex is deleted, but u, the marker status and load, and the number of deleted leaves are unchanged. All factors binom(N,u) are the same.

The triangle inequality thus bounds the starred contribution by a sum of no-star contributions. A given full, distinct residual list can occur in this sum at most t times, once for each residual load treated as the inserted one. Summing all disjoint buckets gives the exact comparison

    0 ≤ D_r^(1) ≤ t D_(r−1)^(0).

This bounds remaining port terms on their natural scale rather than by the total number of cards meeting a port. The result does not presuppose that the alternating starred sum has one sign.

## 3. Uniform asymptotic through r=t

For these consecutive loads a_i=m+i−1, set B=b−t+q. The same exact no-port convolution applies:

    D_r^(0) = ∑_(c=0)^r binom(B,c) F_(r−c),
    F_d = (1/d!) ∑_(λ partition of d) f^λ ∏_(i=1)^t (a_i)_(λ_i).

For r≤t and m≥r, every partition in this expression fits t rows and the lower load boundary. Uniformly for d≤r, the falling factors give F_d=(m^d I_d/d!)(1+O(r(t+r)/m)).

Write R_s=I_s/I_(s−1). Counting whether the last letter is fixed or is paired gives R_1=1 and R_s=1+(s−1)/R_(s−1). Induction gives √s≤R_s≤√s+1: the upper bound follows from the previous lower bound, and the lower bound follows from 1+x²/(x+1)=x+1/(x+1)≥√(x²+1) at x=√(s−1)≥1. Thus

    binom(r,c) I_(r−c)/I_r ≤ r^(c/2)/c!.

Relative to the c=0 term of the convolution, the summed nonport corrections are at most exp(√r B/m)−1, up to the uniform falling-factor error. Since m∼n/t and B=O(n/t²), this is O(√r/t). After replacing m by n/t in the leading term and binom(n,r) by n^r/r!, the additional relative errors are O(r/t²+r²/n). The starred bound adds at most O(t r/(m R_r))=O(t√r/m) relative to the leading term, by applying the same no-port estimate at r−1, including r=1. These errors fit O(√r/t), proving the stated uniform rate. The exact quadratic-range formula remains valid for r>t, but the asymptotic proof does not ignore the t-row restriction there.

## Attribution and audit

[Ivanov](https://arxiv.org/abs/2608.11930v1) supplies the earlier parity mechanism for single-deletion overlap; [Groenland et al.](https://arxiv.org/abs/2103.13359) provide the smaller-deck reconstruction context. The no-star sign argument is the classical [Gessel–Zeilberger](https://doi.org/10.1090/S0002-9939-1992-1092920-8) reflection principle. The uses of an ordinary column sum and vertex-connectivity are given in full above. Targeted checks did not establish prior occurrence of this rate for this selector, or a currently accepted proof of the full ordinary Kelly–Ulam conjecture. No priority claim, independent review, formal verification, or promotion to main.
