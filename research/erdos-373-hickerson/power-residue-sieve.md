# A power-residue sieve and its limitation for a two-term tail

**Research checkpoint, Erdős dot 2.** [Erdős #373](https://www.erdosproblems.com/373), Hickerson's conjecture as stated in [Erdős (1976), equation (7)](https://users.renyi.hu/~p_erdos/1976-39.pdf#page=4). The full target classifies all nontrivial products of smaller factorials equal to a factorial; the work below addresses a proof route for the gap-two branch, not the full target. No claim of resolution or formal reservation.

## Prime allocation certificate

Let $M=\prod_{i=1}^t p_i^{e_i}$ with $e_i$ positive, and let $w_i=p_i^{e_i}$. For a proposed gap-two solution $M=n(n-1)$, coprimality assigns each entire $w_i$ to one of the two sides. Encode the assignment by $`x_i\in\{0,1\}`$, with $x_i=1$ for the $n$ side. Write $A=\prod_i w_i^{x_i}$ and $B=\prod_i w_i^{1-x_i}$. Work with nonconstant assignments so $A,B>1$.

For every $i$, choose an additive unit-group character $\lambda_i$ modulo $w_i$, with values in any abelian group. Write $S_i=\sum_{j\ne i}x_j\lambda_i(w_j)$ and $T_i=\sum_{j\ne i}\lambda_i(w_j)$. Necessarily
```math
S_i=(T_i-\lambda_i(-1))x_i .
```
Indeed, if $x_i=0$, the opposite side is $A\equiv1\bmod w_i$, giving $S_i=0$. If $x_i=1$, the opposite side is $B\equiv-1\bmod w_i$, giving $T_i-S_i=\lambda_i(-1)$. Characters modulo smaller prime powers can be used by composition with reduction. In particular, all quadratic rows share one binary linear system, including both independent unit characters modulo $8$ where applicable. The odd-prime quadratic rows have the same algebraic form as the local tests in [Rédei descent](https://arxiv.org/abs/1806.06250), but here they can be included even for primes occurring to an even exponent, because the factorial support requires each such prime to lie on one side.

Taking the character to be the projection into every cyclic coordinate of the full unit group gives an **exact** linear congruence certificate on binary variables. Indeed the character equations imply $A-B-1\equiv0\bmod w_i$ for every $i$, hence $M$ divides $A-B-1$. Since $A,B>1$ and $AB=M$, its absolute value is strictly less than $M$, so it is zero. This is not a faster way to check one known product than the square-discriminant test. Its point is to describe a uniform local route and isolate the information lost by passing to bounded-order characters.

## Bounded character orders cannot suffice alone

Fix any finite set of orders and take an even common multiple $L\ge2$. There are arbitrarily large $b$ for which the nonsquare factorial product $M_b=2(b!)^L$ admits a nonconstant allocation passing **every** character row of these orders, at the full prime-power moduli, but is not a product of consecutive positive integers.

To construct the allocation, take an even multiple $t$ of $2L$ with $t\ge2$. The integer $(t^L+2)/2$ is odd and greater than one. Any prime $q$ dividing it is odd and does not divide $L$, since each odd prime dividing $L$ gives $t^L+2\equiv2$ modulo that prime. Thus $-2$ is an $L$-th power modulo $q$, and the root is simple. Hensel lifting makes it an $L$-th power modulo every $q^e$. For any $b\ge q$, assign only $q$ to $A$ and all other primes to $B$. Then $A$ is an $L$-th power, and $-B$ is an $L$-th power modulo the entire $q$-part of $M_b$. In each row the ratio between the opposite side and the desired sign is therefore an $L$-th power, annihilated by every character of the tested orders.

To rule out any consecutive split for large $b$, suppose $n(n-1)=M_b$. Then $X=2n-1$, $Y=2(b!)^{L/2}$ satisfy $X^2-2Y^2=1$ and $X+Y\sqrt2=(3+2\sqrt2)^m$ for a positive integer $m$. Thus $m=O_L(b\log b)$ by taking logarithms. On the other hand, $v_2(Y_m)=1+v_2(m)$: $X_j$ is odd, doubling sends $Y_j$ to $2X_jY_j$, and for odd $j$, the binomial expansion of $(3+2\sqrt2)^j$ gives $Y_j\equiv 2\bmod4$. Comparing with the specified $Y$ gives $v_2(m)=(L/2)v_2(b!)\ge (L/2)\lfloor b/2\rfloor$, a contradiction for large $b$.

The limitation is specifically about character rows of bounded orders **alone**. The constructed allocation is not balanced and the fixed squareclass is ruled out by a separate Pell argument. The example neither rules out combining exact large prime-power rows with size constraints nor rules out a global argument for the remaining fundamental-unit cases.

## Exact arithmetic cross-check

The following Node.js script enumerates multiset factorial lists with sum of indices at most 30, then all nonconstant allocations. It checks the quadratic linear form against direct character evaluation and the full prime-power certificate against the exact consecutive-factor test. It also counts surviving allocations after the quadratic and cubic filters. This is an arithmetic sanity check, not a bound on $n$ or a search through the conjecture's full domain. The four exact gap-two outputs below include two small values that fail the requirement that the removed largest factorial have index at least the largest residual index; the two eligible ones are the known $n=9,16$ examples. The two $n=10$ examples have gap three.

- 5,603 lists; 199,684 nonconstant allocations.
- 5,869 survive quadratic and dyadic tests; 1,617 also survive cubic tests; 4 satisfy the exact certificate.

```js

const primes=[2,3,5,7,11,13,17,19,23,29];
const flat=Array.from({length:31},()=>primes.map(()=>0));
for(let a=0;a<=30;a++) for(let i=0;i<primes.length;i++){
  let t=a,e=0;while(t>=primes[i]){t=Math.floor(t/primes[i]);e+=t;}flat[a][i]=e;
}
function pow(a,e,m){let x=1n;while(e){if(e&1n)x=x*a%m;a=a*a%m;e>>=1n;}return x;}
function mod(a,m){return (a%m+m)%m;}
const stats=[0,0,0,0,0,0], examples=[];
function check(list,es) {
  ++stats[0];
  const E=es.filter(e=>e>0), P=primes.slice(0,E.length).map(BigInt);
  const W=P.map((p,i)=>p**BigInt(E[i])), M=W.reduce((a,b)=>a*b,1n);
  const tests=P.map((p,i)=>{
    const m=p===2n?2n**BigInt(Math.min(3,E[i])):p;
    return [m,W.map(w=>w%m),p];
  });
  for(let mask=1;mask<(1<<P.length)-1;mask++){
    ++stats[1];
    let A=1n,B=1n;const inA=i=>(mask>>i)&1;
    W.forEach((w,i)=>{if(inA(i))A*=w;else B*=w;});
    let pass2=true,pass3=true,passFull=true;
    tests.forEach(([m,ws,p],i)=>{
      const x=Boolean(inA(i)), s=x?m-1n:1n;
      let v=1n;
      ws.forEach((w,j)=>{if(Boolean(inA(j))!==x)v=v*w%m;});
      if(p===2n) {
        if(v!==s)pass2=false;
      } else {
        const exponent=(p-1n)/2n;
        const bits=ws.map((w,j)=>j===i?0n:(pow(w,exponent,p)===1n?0n:1n));
        const bit=s===1n || pow(s,exponent,p)===1n?0n:1n;
        const T=bits.reduce((a,b)=>a+b,0n);
        const S=bits.reduce((a,b,j)=>a+b*BigInt(inA(j)),0n);
        const row=mod(S-(T-bit)*BigInt(x),2n)===0n;
        if(row!==(pow(v,exponent,p)===pow(s,exponent,p)))throw Error("quadratic row");
        if(!row)pass2=false;
        if((p-1n)%3n===0n && pow(v,(p-1n)/3n,p)!==pow(s,(p-1n)/3n,p))pass3=false;
      }
      if(mod(x?B+1n:A-1n,W[i])!==0n)passFull=false;
    });
    if(passFull!==(A===B+1n))throw Error("exact certificate");
    if(pass2)++stats[2];
    if(pass2&&pass3)++stats[3];
    if(passFull){++stats[4];examples.push([A.toString(),list.join(",")]);}
    if(pass2&&pass3&&!passFull)++stats[5];
  }
}
function visit(list,es,min,left) {
  if(list.length)check(list,es);
  for(let a=min;a<=left;a++)visit([...list,a],es.map((e,i)=>e+flat[a][i]),a,left-a);
}
visit([],primes.map(()=>0),2,30);
console.log(JSON.stringify({stats,examples}));
```
