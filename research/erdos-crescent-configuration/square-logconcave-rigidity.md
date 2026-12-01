# Capped square diagonal laws are uniform if their densities are log-concave

**Erdős #217, issue #1188. Partial obstruction.** In the [two-sided capped square model](square-diagonal-transport.md), suppose the two nontrivial projected diagonal laws are compactly supported and have log-concave densities. They must both be uniform on intervals of equal length. This removes the endpoint power asymptotic hypothesis for this class. A nontrivial law in this class also cannot be paired with a collapsed point projection.

## Edge tails for one law

Translate one nontrivial law to support interval \([0,W]\), with density \(f\). Write \(g(y)=f(W-y)\), and use \(F,G\) for the two integrals from zero. For \(s>0\) near zero, the mass \(T(s)\) of both signed difference tails, at \(|d|\ge W-s\), and the overlap at shift \(W-s\) are
~~~math
T(s) = 2\int_0^s f(x)G(s-x)\,dx,\qquad
C(W-s)=\int_0^s\min(f(x),g(s-x))\,dx .
~~~
Set \(M(s)=\sup_{0\le t\le s} C(W-t)\). We show that for all sufficiently small \(s>0\), \(T(s)\ge M(s)^2\), with strict inequality for a nonuniform log-concave law.

### Two inward-increasing ends

Suppose \(f,g\) are nondecreasing on \([0,s]\). Then \(M(s)=C(W-s)\): increasing \(t\) increases \(g(t-x)\) on the old integration interval and adds a nonnegative interval. If there is an interior crossing \(a+b=s\) with \(f(a)=g(b)=k\), the overlap is \(P+Q\) for \(P=F(a), Q=G(b)\). The triangle \(x+y\le s\) has the rectangle \([0,a]\times[0,b]\) and two disjoint wedges (ignoring boundaries). The rectangle contributes \(PQ\) to \(T(s)/2\). The wedge with \(x\le a,\ y>b\) contributes at least
~~~math
 \int_0^a f(x)\bigl(G(b+a-x)-G(b)\bigr)\,dx
 \ \ge\ \int_0^a f(x)\bigl(P-F(x)\bigr)\,dx=P^2/2.
~~~
Indeed the first bracket is at least \(k(a-x)\) and the second is at most that much. The other wedge contributes at least \(Q^2/2\) by exchanging the ends. It follows that \(T(s)\ge(P+Q)^2\), strictly if both ends are strictly increasing on this interval. Uniform \(f=g\) gives equality, independently of the chosen split.

### Log-concave end behavior

A log-concave density on a compact interval has finite one-sided endpoint limits (possibly zero): the concave log density is bounded above near each endpoint by extrapolating a fixed interior secant. It is continuous in the interior and its endpoint limits exist by concavity. Let those limits be \(A,B\).

* If \(A=B\), a nonuniform density increases strictly inward at both ends on some short interval. For \(A=B>0\), concavity of the log density and an interior value above the common endpoint value give positive secant slopes near the left endpoint and negative slopes near the right. The same reasoning applies when both endpoints vanish. More explicitly, fix a positive interior value and choose the end neighborhood where values are smaller; comparison with a secant to the interior gives strict inward increase there. The two strictly increasing ends have an interior crossing for every sufficiently small \(s\), so the wedge argument is strict. The uniform law satisfies equality.
* If \(A,B>0\) and differ, \(T(s)\sim ABs^2\), and \(M(s)\sim \min(A,B)s\), by the uniform endpoint approximations. Thus \(T(s)/M(s)^2\) tends to \(AB/\min(A,B)^2>1\).
* If exactly one endpoint limit is zero, say \(A=0<B\), put \(\eta(s)=\sup_{0<x<s}f(x)\to0\). Then \(M(s)\le F(s)\), while \(G(s-x)\ge(B/2)(s-x)\) for short enough \(s\). Since \(F(s)-F(x)\le\eta(s)(s-x)\), integration gives
  ~~~math
  T(s)\ge B\int_0^s f(x)(s-x)\,dx
      \ge B F(s)^2/(2\eta(s)) .
  ~~~
  This again gives strict inequality for small \(s\). The reverse labeling is symmetric.

## Combining the diagonals

Apply the [distributional prefix inequality](square-diagonal-transport.md) to the two signed tails at the greatest span \(W\). If only one law has that span, the other has no overlap or difference mass on the tails for small \(s\). The greatest-span law alone then has \(T\ge M^2>M^2/2\), a contradiction; the same argument treats a point projection paired with a nontrivial compact log-concave density. If both spans are greatest, each contributes at least its own squared overlap supremum, with strict inequality from either nonuniform end profile. But
~~~math
M_1^2+M_2^2\ge (M_1+M_2)^2/2,
~~~
and the right-hand side is already the entire permissible rank-prefix mass. Thus the laws must both be uniform, on equal-length intervals up to translation.

This deduction is first order. Even equal uniform marginals can obey all these scalar tail bounds. What remains is joint two-dimensional compatibility, removing the log-concavity and degree-cap assumptions, and the unrestricted [Erdős #217](https://www.erdosproblems.com/217).
