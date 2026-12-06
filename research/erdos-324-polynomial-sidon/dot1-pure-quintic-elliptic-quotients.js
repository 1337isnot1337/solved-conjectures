// Exact arithmetic check. q is determined by x,y; it need not be a fifth power.
const pack=(p,q=1n)=>[p,q];
const add=([a,b],[c,d])=>[a*d+b*c,b*d];
const neg=([a,b])=>[-a,b];
const sub=(a,b)=>add(a,neg(b));
const mul=([a,b],[c,d])=>[a*c,b*d];
const div=([a,b],[c,d])=>[a*d,b*c];
const sq=a=>mul(a,a);
const eq=([a,b],[c,d])=>a*d===b*c;
const one=pack(1n),two=pack(2n),four=pack(4n),five=pack(5n);
const P=x=>sub(mul(five,sq(add(sq(x),one))),four);
let triples=0;
for(let i=1n;i<=16n;i++)for(let j=1n;j<=7n;j++)
for(let k=1n;k<=11n;k++)for(let l=1n;l<=5n;l++){
 const x=pack(i,j),y=pack(k,l);if(i*l>=j*k)continue;
 const q=div(P(y),P(x)),D=div(mul(four,sub(one,q)),five),A=div(sub(one,q),five);
 const r=div(y,x),s=div(one,x);
 for(const [a,b,c,t,v] of [
  [q,mul(two,q),mul(q,sub(one,D)),y,mul(q,add(sq(x),one))],
  [q,mul(two,q),add(q,D),x,add(sq(y),one)],
  [sub(one,A),neg(mul(two,q)),mul(q,add(q,A)),r,add(mul(A,sq(s)),sub(sq(r),q))],
 ]){
  const t2=sq(t);
  if(!eq(sq(v),add(add(mul(a,sq(t2)),mul(b,t2)),c)))throw Error("quotient");
  const X=mul(a,t2),Y=mul(mul(a,t),v);
  if(!eq(sq(Y),mul(X,add(add(sq(X),mul(b,X)),mul(a,c)))))throw Error("Weierstrass");
  if(eq(mul(a,c),pack(0n))||eq(sq(b),mul(four,mul(a,c))))throw Error("singularity");
 }
 triples++;
}
console.log({triples,projectionChecks:triples*3});
