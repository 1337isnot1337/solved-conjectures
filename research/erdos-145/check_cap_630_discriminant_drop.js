// Exact height and leading-coefficient threshold checks.
const Q=750000000n,h=120442500n,h1=121875000n,eta=75n,kappa=750n,mu=37500n,a6=67500000n,a5=87000000n;
const p=98n*h/75n+kappa,p1=98n*h1/75n+kappa,v=Q-h,vmin=Q-h1;
const zMax=131820000n; // .17576
const T=p*(Q-2n*p)+eta*v; // t*Q*v
if(!(16n*zMax>Q+7n*p1+2n*h1+16n*mu))throw Error("stage cap");
if(!(5n*(Q-492n*h1/100n-kappa)>Q && 5n*T<v*v && v*v<6n*T))throw Error("strip weights");
// These endpoint derivative bounds extend by the coarse bounds
// v>=vmin, p>=p(h0), p(1-2p)<=1/8 and p'<1.31.
if(!(98n*100n<131n*75n && 25n*75n*Q*Q+200n*98n*(Q-4n*p)*vmin<88n*75n*vmin*vmin))throw Error("t derivative");
// Integral numerators at scale Q*v.
const L=(3n*Q+9n*p-52n*h+55n*eta)*v+24n*T;
for(const [j,a,B] of [[6n,a6,13755n],[5n,a5,34739n]]){
 const lhs=2n*L+((16n-j)*p-2n*Q)*v;
 if(!(100000n*lhs<B*Q*v && lhs<((8n-j)*a-7n*mu)*v && lhs<(vmin+4n*a-j*zMax-7n*mu)*v))throw Error("leading coefficient");
}
console.log({degreeAtMostFiveFrom:'.09',degreeAtMostFourFrom:'.116'});
