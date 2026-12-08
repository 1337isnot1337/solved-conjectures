# Erdős #124: a nonzero class-total product barrier with unrestricted parent height

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).

The [earlier near-collision lemma](https://github.com/1337isnot1337/solved-conjectures/commit/b39aea7)
used the separate exact-zero lemma to handle exceptional subspaces.
For **nonzero** targets, the same target survives rational elimination
within those subspaces. This removes both the shared-prime restriction
on the size exponent and any a priori height cap. Exact zero is not
covered by the new result.

### Lemma

Fix integers a_1,...,a_m≥2, nonzero rational coefficients c_i,
and ε>0. Write Q_i(Y)=a_i^ceil(log_{a_i}Y). For all sufficiently
large Y, let x_i be arbitrary nonzero integer multiples of Q_i(Y).
Let t=∑_i c_i x_i, and order the absolute sizes
X_1≤...≤X_m of the x_i (ties allowed). Then if t≠0,
```math
 |t|\prod_{j=1}^{m-1}X_j \gt Y^{m-\varepsilon}.
```
The empty product is 1. In particular this applies even if the
a_i share prime support or are multiplicatively dependent.
The onset is not claimed effective.

### Proof by elimination in the exceptional subspaces

Use induction, simultaneously for every fixed list of roots
and coefficients. With one coordinate, |t|≥|c_1|Y is enough.

Suppose the stated inequality fails in dimension m≥2.
Since t is a nonzero rational with fixed common denominator
bound, the product of the m−1 smallest sizes is O(Y^(m−ε)).
Each factor is at least Y. Thus X_{m−1}=O(Y^(2−ε));
also |t|≤Y^(1−ε), and the fixed nonzero coefficient on
the largest coordinate in t gives X_m=O(X_{m−1}+|t|)=O(Y²).
This obtains the polynomial height bound without assuming it.

At infinity take the form t and all coordinate forms except
the largest coordinate. These m forms are independent, because
the omitted coefficient is nonzero. Treat the finitely many
choices of largest index separately. At each prime dividing the
product of the a_i take all coordinate forms. The product of
the finite-place values is at most ∏ Q_i(Y)^(-1)≤Y^(-m).
The full product is therefore at most Y^(-ε), a fixed power
saving in sup norm by X_m=O(Y²). The
[p-adic Subspace Theorem, Theorem 11.1.2](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf#page=2)
puts these integer vectors into finitely many proper rational
subspaces for each chosen index.

For each subspace take a fixed nonzero rational relation among
the coordinates; eliminate one variable having nonzero coefficient
in that relation. Express **the same t** as a rational linear
form in the remaining variables. Drop any variables whose new
coefficients are zero. At least one variable survives since
t≠0. If m' variables survive, each deletion reduces the product
of all but the largest remaining absolute sizes by a factor
at least Y: deleting a non-largest removes its own magnitude;
deleting a largest removes a second-largest from the product instead.
Consequently the supposed counterexample gives
|t| times the new product at most Y^(m'−ε).
All surviving divisibilities remain unchanged, and the new
coefficients are fixed on this subspace. The induction hypothesis
now excludes it at large Y. Taking the maximum threshold over
the finite choices closes the induction.

### Consequences for power trades

Group a signed trade of distinct labelled high powers (all at
least Y and coefficients ±1) by primitive root, dropping zero
class totals. Their net totals obey the divisibilities of the lemma.
If there are m≥2 nonzero classes and 0<|t|≤Y^(1−δ)
for fixed 0<δ≤1, then their second-largest absolute class
total exceeds Y^(1+(δ−ε)/(m−1)), for any fixed 0<ε<δ.
Indeed the product is at most the (m−1)-st power of that total.
The two largest net classes must each have a physical parent
of that order up to a fixed factor: the absolute total weight
at most P per ray is O_D(P) by the geometric series. In particular
a bounded target needs two classes with parent height at least
Y^(1+1/(m−1)−o(1)). A single nonzero class cannot hit a
fixed target at sufficiently high Y.

More generally, for height caps O(Y^(1+η_i)) per class the
short-difference obstruction holds whenever the sum of the m−1
smallest allowed η_i is <δ. One class can be left wholly
uncapped if the remaining exponents satisfy that inequality.
This quantifies a barrier to any fixed small correction from a
short high packet, including the signed trades of
[the balanced-ternary model](https://github.com/1337isnot1337/solved-conjectures/commit/351613b7).
The bound neither supplies those corrections at greater height
nor excludes exact collisions. It does not establish completeness.

### Exact bookkeeping diagnostic

The replay checks 4,480 product-deletion steps and 1,681 rational
elimination identities. It does not evaluate the Subspace Theorem.

~~~js

let deletionChecks=0,linearChecks=0;
const abs=x=>x<0n?-x:x;
function product(A){
 if(!A.length)throw Error("nonempty product input");
 const B=A.map(abs).sort((a,b)=>a===b?0:a>b?1:-1);
 return B.slice(0,-1).reduce((p,x)=>p*x,1n);
}
for(let r=2;r<=8;r++)for(let j=0;j<128;j++){
 const x=Array.from({length:r},(_,k)=>BigInt(19+((j*53+k*71+k*j)%251)));
 const p=product(x);
 for(let k=0;k<r;k++){
 const z=x.filter((_,i)=>i!==k), q=product(z);
 if(p%q!==0n || p/q<19n)throw Error("bad product deletion");
 deletionChecks++;
 }
}
for(let j=-20n;j<=20n;j++)for(let k=-20n;k<=20n;k++){
 // a.x=0 for a=(2,3,-5), original coefficients c=(4,-1,7).
 const x=[5n*j,5n*k,2n*j+3n*k];
 const L=4n*x[0]-x[1]+7n*x[2];
 if(5n*L!==34n*x[0]+16n*x[1])throw Error("elimination changed L");
 linearChecks++;
}
return {deletionChecks,linearChecks};
~~~
