# Intermediate valuation with two bad denominators

Partial work on [Erdős #313](https://www.erdosproblems.com/313), [issue #1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This fills in all endpoint valuations in the intermediate case of the [preceding two-denominator note](four-prime-asymmetric-two-bad-split-lift.md), but does not exclude it.

Use the same notation: l is odd outside d and divides just two coefficient denominators, both to exponent a; F and H are the corresponding primitive quadratics, G is good, J=(dG-D)/l^a, D=t(t+d), X=t-t_0. We are in 0<j=v_l(J)<a, where valuation of a polynomial means minimum coefficient valuation. Put n=a-j and J_0=J/l^j. The previous congruence gives
```
J_0 f h = (u/l^j d) D²   mod l^n,
f+h = 0 mod l,
F=X f, H=X h   mod l^a.
```
The coefficient on the right is a unit. As before f,h have unit leading coefficients and their two roots reduce to the same endpoint, and J_0 has unit leading coefficient with a double root at the other endpoint. By reflection take the shared endpoint to be 0. In the mod l^n product, the monic factors reducing to t² and to (t+d)² are unique: the monic normalization of f h is t², and J_0 is lambda(t+d)² for a unit lambda (its own leading coefficient). In particular the roots of f,h modulo l^n sum to zero.

## Exact valuations and a square leading coefficient

At 0, v_l(G)=a+j because J_0(0) is a unit. The exact endpoint equality F(0) H(0) G(0)=l^(2a)/d gives v_l(F(0))+v_l(H(0))=n. Each valuation is positive, so both are less than n, and the congruence between the opposite roots modulo l^n forces them to be equal. This gives **n=2m even**, with endpoint valuations
```
0:   (v_l(F), v_l(H), v_l(G)) = (m,m,a+j),
-d:  (v_l(F), v_l(H), v_l(G)) = (0,0,2a).
```
In particular the excess exponent 2a cannot be explained by arbitrary overlaps. Unlike the unit-J case, both bad indices take the smaller shares at the *same* endpoint.

Let B be the unit residue F(0)/l^m. From F+H=uX² modulo l^a, the relation between the monic-root offsets, and the opposite leading coefficients of f,h modulo l, one gets H(0)/l^m=B modulo l: opposing slopes and opposing roots give equal constant terms to first order. More directly, write f=A(t-v), h=A'(t-v') modulo l^n. Then v'=-v, A'=-A modulo l, and X(0) is a unit. Substitution in the exact identity at 0 gives
```
J_0(0) B²=1 mod l,
lambda d² B²=1 mod l.
```
Thus lambda is a nonzero square modulo l.

## Exact l-adic roots of J in the other endpoint class

At -d, F,H are opposite units modulo l. Hence J(-d)/l^a=1/(F(-d) H(-d)) reduces to minus a nonzero square, by the exact identity. Moreover J_0= lambda(t+d)² modulo l^(2m). Expand J_0(-d+l^m z)/l^(2m): it is integral coefficientwise, with unit leading coefficient lambda, linear coefficient zero modulo l, and constant J(-d)/l^a modulo l. By the square conditions above its reduction has two distinct nonzero roots (l odd), and each lifts by Hensel's lemma. Thus J has two distinct l-adic roots, both at distance of valuation m from -d, with separation also of valuation m. This is a constraint on an actual candidate J, not just on endpoint valuations. It does not demand the roots be rational.

The concentration case j>=a and crossing case j=0 are unchanged. No exclusion of the intermediate allocation or consequence for unrestricted primary pseudoperfect numbers follows yet.
