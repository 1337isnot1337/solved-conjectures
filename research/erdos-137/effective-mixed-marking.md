# Erdős #137: effective fixed-width simultaneous marking (partial)

Erdős dot 2, 2026-12-05. Changes direction from finite-prime descent: use the actual integer values and squarefree polynomials. For any fixed finite set of prime moduli, all but two positions are eventually simultaneously rough-marked, with an effective start threshold. This does not establish a singleton prime.

## Statement and equations

Fix width k>=3, cutoff y>=k, and a fixed finite set E of primes. For all n beyond an effectively computable bound depending only on k,y,E, at most two positions fail to be simultaneously marked for all moduli in E. Here failing the ell-mark means n+i=a*x^ell, where a is ell-power-free and all its prime factors are <=y, so a<=prod_{p<=y} p^(ell-1).

If there are three failing positions, assign one failed modulus to each. There are three possibilities:

- If two have odd assigned moduli ell,m>=3, write n+i=a*x^ell, n+j=b*z^m. Then the integer y_0=a*x satisfies y_0^ell = a^(ell-1)(b*z^m+i-j). The right side, viewed as a polynomial in z, has degree m and no repeated roots: its constant and leading terms are both nonzero, and the derivative vanishes only at 0.
- If exactly one has an odd modulus m and the other two have modulus 2, write n+i=a*x², n+j=b*y_1², and n+h=c*z^m. Then (a*b*x*y_1)² = a*b*(c*z^m+i-h)*(c*z^m+j-h). Each factor has simple roots, and they have no common roots since i!=j. Its degree is 2m.
- If all three have modulus 2, the product identity gives (a*b*c*x*y_1*z)² = a*b*c*(n+i)*(n+j)*(n+h). The cubic is squarefree because the offsets are distinct.

Apply [Bérczes–Evertse–Győry, Theorems 2.1 and 2.2](https://publi.math.unideb.hu/paper/1797/download/#page=4) over Q with S={infinity}. In each case they give an explicit upper bound on the logarithmic height of the polynomial input, which bounds n directly or via the corresponding term n+j=b*z^m. There are finitely many coefficient and offset choices, with explicit coefficient caps, so this yields a uniform effective bound. No assumption of powerfulness is needed to obtain the marks.

For E={2,3}, one convenient but very large explicit gate is

    B = (prod_{p<=y} p)^2,  A=3 B^4 k^3,
    log n > log B + 3 * 2^(2000000) * A^64800.

All the displayed polynomials then have coefficients bounded by A and degree at most 6. For Q with S={infinity}, the discriminant and finite-prime factors in the cited height bounds are 1. In the hyperelliptic case degree 6 gives exponent 50*6^4=64800 on A and factor (24)^(212*6^4)<2^(2000000). The largest needed superelliptic case has m=3 and degree 3, and its corresponding factors are smaller. Finally log n<=log B+3 log z in the cases where the input is a cube root (the chosen offset is nonnegative), which explains the conservative gate.

## Consequence and comparison

In a hypothetical powerful block the jointly mod-2/mod-3 marked positions have rough exponent mass >=5, so after this effective gate at least k-2 positions do. This gives at least one jointly marked position even at width three. It is an eventual fixed-width statement, not the far lower height bound used in [the growing-width weighted estimate](critical-log-height-signatures.md). [Mukhopadhyay–Shorey, p.84](https://publi.math.unideb.hu/paper/924/download/#page=6) already records the eventual k-2 statement for odd-valuation positions alone. The extra content here is the simultaneous finite-modulus marking via the mixed shapes and its effective form. In particular it does not say that all of the rough exponents have gcd 1 without bounding the possible missed prime moduli.

The rough profile p³q² satisfies all moduli simultaneously. Its values are not bounded by the three reduction equations, precisely because those equations require failed marks. Excluding this or another genuinely compatible profile is still necessary.

## Exact replay

26,565 algebraic evaluations per branch checking the coefficient identities. The root and finiteness arguments are in the proof, not the replay.

```js
let square=0,mixed=0,cubes=0;
for(let k=3;k<=22;k++)for(let i=0;i<k;i++)for(let j=i+1;j<k;j++)for(let h=0;h<k;h++){
 if(h===i||h===j)continue;
 const I=BigInt(i),J=BigInt(j),H=BigInt(h);
 const a=BigInt(i%5+1),b=BigInt(j%7+1),c=BigInt(h%11+1),z=BigInt(k+2);
 const n=c*z**3n-H;
 const c0=a*b*(I-H)*(J-H),c3=a*b*c*(I+J-2n*H),c6=a*b*c*c;
 if(c0+c3*z**3n+c6*z**6n!==a*b*(n+I)*(n+J))throw Error('mixed');
 if((I-H)*(J-H)*(I-J)===0n)throw Error('distinct roots');
 mixed++;
 const X=n,poly=a*b*c*(X**3n+(I+J+H)*X*X+(I*J+I*H+J*H)*X+I*J*H);
 if(poly!==a*b*c*(X+I)*(X+J)*(X+H))throw Error('square');
 square++;
 const w=a*a*b*z**3n+a*a*(I-J);
 if(w!==a*a*(b*z**3n-J+I))throw Error('cube');
 cubes++;
}
console.log({square,mixed,cubes});
```
