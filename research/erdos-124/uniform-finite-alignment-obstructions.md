# Erdős #124: effectively finite alignment obstructions

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
This replaces the finite search ceiling by an unconditional, though
very large, effective cutoff. It does not settle completeness.

Let D be any finite set of distinct integer bases at least 3,
let σ = ∑ 1/(b−1) ≥ 1, and let p_b(n) be the least power of b
at least the integer n ≥ 2. Define the nonnegative offset budget
```math
T_D(n)=\sum_{b\in D}\frac{p_b(n)-n}{b-1}.
```
**Uniform lemma:** If T_D(n) ≤ 2, then log n < 10^14.
No gcd or cardinality hypothesis on D is needed.

### Proof of the uniform lemma

Put t = log n and suppose t ≥ 10^14. Use the adaptive
base cutoff B = ceil(16t), so B ≤ 17t. Each candidate with
b ≤ n satisfies p_b(n)−n ≤ 2(b−1). For a fixed
exponent e ≥ 2, at most one candidate b can have p_b(n)=b^e:
if u<v were two, then v^e−u^e ≤ 2(v−1), contrary to
v^e−u^e ≥ v²−(v−1)² = 2v−1. At exponent 1
the only candidate b ≤ n is b=n. Also b^e ≤ 3n, so the
number of possible exponents is at most log(3n)/log 3 ≤ 2t.
The total reciprocal mass of B<b≤n is therefore at most 1/8.

If there are m candidates b>n, order them increasingly. Their
budget is at least ∑_{i=1}^m i/(n+i−1) ≥ m(m+1)/(2(n+m−1)).
Thus m ≤ 2√n+3 and their reciprocal mass is at most
(2√n+3)/n < 1/16 (even for n≥4096). In particular the
mass of bases ≤B exceeds 3/4.

A single multiplicative dependence class is contained in the
powers of an integer primitive root a. For a=2, base 2 is
excluded and the total is at most 1/3+2/7; for a≥3 the
total is at most 1/2+3/16. Both estimates sum a geometric
upper bound after the first allowed power. Consequently there
are multiplicatively independent a,b ≤B among the candidates.

Write A=a^i, C=b^j for their next powers. Independence gives
A≠C; both lie in [n,n+2B]. Then
```math
0<|A/C-1|\le 2B/n,\qquad m_0=\max(i,j)\le 2t.
```
Apply the degree-one, two-log multiplicative form of
[Matveev's bound](https://www.mathnet.ru/eng/im314)
(as stated, for example, in [Theorem 3 of this application](https://math.colgate.edu/~integers/s84/s84.pdf#page=3))
with heights log a, log b and exponent bound m_0. The resulting
constant 1.4·30^5·2^4.5 is less than 10^9. With L=log(34t),
the lower bound and displayed upper bound imply
```math
 t < 10^9 L^3 + L .
```
At t=10^14 one has L<36 and the right side is <10^14.
Both L^3/t and L/t decrease for L>3, so the inequality is
impossible for any larger t as well. This closes the uniform
large-cut tail, without assuming a finite shortlist of small
base pairs independent of n.

### Consequences and remaining computation

Write S_0(n) for the sum of labelled powers of exponent ≥0 strictly
below n. The exact identity is
```math
S_0(n)=\sigma(n-1)+T_D(n).
```
For critical σ=1, aligned surplus F_0(n)=S_0(n)+1−n
equals T_D(n); all F_0≤2 cuts are now in a finite
range. For strict σ>1, a tight cut S_0(n)=n gives
T_D(n)=1−(σ−1)(n−1)<1 and falls in the same range.
The [previous exact census](https://github.com/1337isnot1337/solved-conjectures/commit/e4a13ae)
up to 10^40 is not extended by actual enumeration here.

There are only effectively finitely many exceptional base sets
in both cases, not just finitely many possible cuts. For each
n in the bounded range enumerate E=D∩[3,n] and the number j of
bases above n. In the strict case j=n−S_0(E;n); in the critical
case use S_0(E;n)+j≤n+1. The j tail denominators d=b−1
are distinct increasing integers ≥n. In the critical case
their reciprocal sum equals the remaining rational R=1−σ_E;
at each node with j'>0 remaining slots one must have R>0
and the next d≤j'/R. Thus the recursion is finite.

In the strict case require the reciprocal sum >R. Before
the last slot is used, any partial family E' of chosen bases
has S_0(E';n)≤n−1, since an unused tail base will contribute
its label 1. If σ_{E'}≥1 then the identity forces σ_{E'}=1
and T_{E'}(n)=0. All its next powers would equal n, putting
all its bases in one multiplicative class, which has mass <1.
Hence R is strictly positive whenever a slot remains, and
the next d<j'/R. This also gives an effective finite
recursion, even if the final strict mass can approach 1 in
unrelated families. The j=0 case needs only a finite test on E.

In particular [the strict aligned branching hypothesis](https://github.com/1337isnot1337/solved-conjectures/commit/b9940f1)
concerning late tight cuts fails in at most finitely many
base sets. The sharper finite census and the possibility of a
different chart for all remaining exceptional families are open
here. This is a structural simplification of the omission-tree
argument, not a contradiction to the existence of omissions.

### Exact/small replay

The script checks 2,857 sample cuts, 5,843 candidate exponent
placements, 541,518 tail-count inequalities, and the exact
constant comparisons at the analytic cutoff. The sample
tail comparisons use floating square roots only as diagnostics;
the proof of the bound follows by substitution and monotonicity.
The analytic Matveev bound is invoked, not computed by replay.

~~~js

let cuts=0,candidates=0,tail=0;
for(let n=2;n<=20000;n+=7){
 const E=new Set();
 for(let b=3;b<=n;b++){
  let p=b,e=1;while(p<n){p*=b;e++;}
  if(p-n>2*(b-1))continue;
  if(E.has(e))throw Error("nonunique exponent");
  if(e===1&&b!==n)throw Error("first exponent");
  E.add(e);candidates++;
 }
 cuts++;
 for(let m=1;m*(m+1)<=4*(n+m-1);m++){
  if(m>2*Math.sqrt(n)+3)throw Error("tail bound");
  tail++;
 }
}
let P=1n,F=1n,S=1n;
for(let k=1n;k<=80n;k++){P*=36n;F*=k;S=S*k+P;}
if(S<=34n*10n**14n*F || 10n**9n*36n**3n+36n>=10n**14n)
 throw Error("Matveev cutoff");
if(49n*30n**10n*2n**9n>=25n*10n**18n)throw Error("constant");
return {cuts,candidates,tail};
~~~
