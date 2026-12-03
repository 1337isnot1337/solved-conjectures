// Check the rational 26-group occupancy constants, without constructing k.
const A=(n,d=1n)=>[BigInt(n),BigInt(d)],add=(a,b)=>[a[0]*b[1]+b[0]*a[1],a[1]*b[1]],sub=(a,b)=>add(a,[-b[0],b[1]]),mul=(a,b)=>[a[0]*b[0],a[1]*b[1]],div=(a,b)=>[a[0]*b[1],a[1]*b[0]],lt=(a,b)=>a[0]*b[1]<b[0]*a[1],sq=a=>mul(a,a),one=A(1);
const check=v=>{if(!v)throw Error('inequality failed');};
const G=A(26),d=A(7),exponent=A(12750000),lambda=mul(exponent,A(6931,10000)),delta=A(1,3200),f=A(998,1000),c=A(999,1000);
const eta=A(1,10000000),u=A(1,100000),cs=add(div(A(2),A(5399,10000)),A(3,10000));
const t0=mul(f,mul(delta,lambda));
const prob=sq(div(f,mul(sub(c,f),lambda)));
const ceiling=add(div(mul(G,add(one,u)),mul(t0,mul(sub(one,u),sub(one,eta)))),div(mul(add(cs,u),mul(add(one,u),add(one,eta))),mul(sq(sub(one,u)),sq(sub(one,eta)))));
const upper=A(1,1000000000); // 10/k < 10^-9.
check(lt(A(2755),t0));
check(lt(prob,A(13,1000000000)));
check(lt(div(mul(A(4),f),lambda),sub(one,c)));
check(lt(sub(one,eta),div(sub(one,prob),add(one,upper))));
check(lt(div(add(one,upper),sub(one,prob)),add(one,eta)));
check(lt(ceiling,div(G,d)));
const approximate=a=>Number(a[0])/Number(a[1]);
console.log({T_lower:approximate(t0),tail_upper:approximate(prob),moment_ratio_upper:approximate(ceiling),target:26/7});
