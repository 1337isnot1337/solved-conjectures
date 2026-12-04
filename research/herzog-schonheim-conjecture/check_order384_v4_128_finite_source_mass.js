// Erdős #274: finite-source 6, exterior mass after the universal 128.
const U=10n**12n, B=9n, ceil=(a,b)=>(a+b-1n)/b;
function bound({omit=[], discount=[], mode="all", extra=0n}) {
 const pool=new Map(), not=new Set([128n,...omit.map(BigInt)]), half=new Set(discount.map(BigInt));
 for(let b=0n;b<=B;b++)for(let c=0n;c<=B;c++)for(let a=0n;a<=2n*(b+c);a++){
   const r=2n**a*3n**b*5n**c;
   const types=[[192n,384n],[384n,384n],[96n,192n],[192n,192n]];
   if(mode==="all"||mode==="640"&&c>0n||mode==="640odd"&&c>0n&&a<=2n*(b+c-1n)||mode==="768"&&(a>0n||b>0n))types.push([128n,384n]);
   for(const [m,w] of types){
     const d=m*r;
     if(not.has(d)||(half.has(d)&&w>192n))continue;
     if(w>(pool.get(d)??0n))pool.set(d,w);
   }
 }
 // Sum of the five multipliers is at most nine.
 const x=3n**(B+1n),y=5n**(B+1n),tail=ceil(135n*U*(x+y),4n*x*y);
 return [...pool].reduce((z,[d,w])=>z+ceil(U*w,d),tail)+extra*U;
}

const tests=[
 ["Neither 96 nor 192 meets X",{omit:[96,192]},9n],
 ...[288,640,768].map(d=>["96 stays in E, 192 crosses, "+d+" misses X",{omit:[96,192,d],extra:1n},9n]),
 ["640 exterior singleton from odd radical",{omit:[96,192],mode:"640odd"},7n],
 ["No exterior 640, 768, or 1280",{omit:[96,192,640,768,1280]},7n],
 ...[288,384].map(d=>["192 singleton, 768 index-four singleton, "+d+" misses X",{omit:[96,192,d],mode:"768"},7n]),
 ["192 singleton, 768 index-four singleton, no 480 or singleton 960",{omit:[96,192,480],discount:[960],mode:"768"},7n],
];
for(const [title,opts,required] of tests){
 const upper=bound(opts);
 console.log(title,String(upper),String(required*U));
 if(upper>=required*U)throw Error("A certified cap did not contradict required coverage.");
}