# Descent when extraction of an exact prime power is allowed

For a positive integer $t$, an exact prime-power factor is $p^b$ with $p^b\mid t$ and $p^{b+1}\nmid t$. Consider two directed moves on integers at least 2. One applies $\sigma$. The other replaces an integer by any of its exact prime-power factors.

**Partial theorem.** Every integer $n\ge2$ reaches 2 in $O(1+\log\log(n+2))$ moves. The constant is absolute. In particular every nonempty set of integers at least 2 closed under both moves contains 2.

## Reaching a power of 2

An even integer gives its exact power of 2 immediately. An odd nonsquare has an even divisor sum. For an odd square, extract any exact prime-power factor $p^b$, where $b$ is positive and even. By Ljunggren's theorem the only positive solutions of $1+x+\cdots+x^{k-1}=y^2$ with $x>1$ and $k>2$ are $(x,k,y)=(3,5,11),(7,4,20)$. Thus $\sigma(p^b)$ is an odd nonsquare unless $p^b=81$. In the exceptional case the forward steps are $81,121,133,160$. In every case an even integer is reached with at most one extraction and three divisor-sum steps. Its exponent at 2 is $O(\log(n+2))$ since $\sigma(t)\le t^2$ for $t\ge2$. [Ljunggren's theorem as stated in Lemma 4](https://math.colgate.edu/~integers/m34/m34.pdf#page=4)

## Halving the exponent

Start from $2^a$, with $a\ge3$, and let $M=2^{a+1}-1$. Suppose first that $M$ has at least two distinct prime divisors. As $M\equiv3\pmod4$, it has an exact prime-power factor $q^b$ with $b$ odd. The number $\sigma(q^b)$ is even. Extract its exact power $2^r$. We claim $2r\le a+1$.

If $b=1$, then $2^r\mid q+1$ and $r\le a+1$. The complementary factor $M/q>1$ is congruent to 1 modulo $2^r$. Consequently

```math
(2^r-1)(2^r+1)\le M=2^{a+1}-1.
```

If $b\ge3$, the 2-adic lifting formula gives $r=v_2(q+1)+v_2(b+1)-1$. Thus

```math
2^{2r}\le (q+1)^2((b+1)/2)^2\le 3q^b\le M.
```

For the middle inequality the ratio of its left side to $q^b$ is largest at $q=b=3$ on odd $q,b\ge3$, where it is $64/27$. Indeed $(q+1)^2/q^b$ decreases with $q$, and increasing $b$ by two multiplies the ratio by $((b+3)/(b+1))^2/q^2<1$. The last inequality uses the other prime divisor of $M$. This proves the claim.

If $M$ is a prime power, it is prime. An even exponent is impossible modulo 4, and for odd $b>1$ the factor $(q^b+1)/(q+1)$ is odd and exceeds 1, whereas $M+1$ is a power of 2. Now $a+1$ must be an odd prime. Follow the two steps from $2^a$ to $M$ to $2^{a+1}$. The next Mersenne number $2^{a+2}-1$ factors into the coprime odd integers $2^{(a+2)/2}-1$ and $2^{(a+2)/2}+1$, both greater than 1. Applying the preceding case produces an exponent $r\le(a+2)/2$.

Each round has at most six moves and satisfies $r-2\le(a-2)/2$. It reaches exponent at most 2 in $O(1+\log a)$ rounds. Exponent 1 is the goal, and from exponent 2 the path is $4,7,8,15,5,6,2$, using extractions at 15 and 6. This proves the theorem.

## Obstruction to transferring the descent

The factor move can leave the original forward orbit. Already the move from 6 to 2 would require the orbit of 5, which goes immediately to 6, to meet the orbit of 2. This is the classical unproved pair. The descent proves reachability for the enlarged graph and gives a test for proposed component invariants that survive extraction. It leaves the [original conjecture](README.md) open.
