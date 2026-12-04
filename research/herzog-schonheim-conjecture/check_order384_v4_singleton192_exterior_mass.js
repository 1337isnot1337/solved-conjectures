// Erdős #274: rigorous reciprocal envelope on the seven remaining A4 coordinates.
const U=10n**12n, B=9n, ceil=(a,b)=>(a+b-1n)/b;
function bound(mode, deleteRows=[], forceEdge=[]) {
 const pool=new Map(), removed=new Set([128n,192n,...deleteRows.map(BigInt)]), edge=new Set(forceEdge.map(BigInt));
 for(let b=0n;b<=B;b++)for(let c=0n;c<=B;c++)for(let a=0n;a<=2n*(b+c);a++){
   const r=2n**a*3n**b*5n**c;
   const types=[[192n,384n],[384n,384n],[288n,192n],[576n,192n]];
   if(edge.has(192n*r))types.push([192n,192n]); // Enlarge to the index-four crossing option for a restricted label.
   if(mode==="all"||mode==="640"&&c>0n||mode==="768"&&(a>0n||b>0n))types.push([128n,384n]);
   for(const [m,w] of types){
     const d=m*r;
     if(removed.has(d)||(edge.has(d)&&w>192n))continue;
     if(w>(pool.get(d)??0n))pool.set(d,w);
   }
 }
 // Credit every possible contribution outside the exponent box, even duplicates;
 // sum W/m across the five families is at most 7.
 const x=3n**(B+1n),y=5n**(B+1n);
 const tail=ceil(105n*U*(x+y),4n*x*y);
 const upper=[...pool].reduce((z,[d,w])=>z+ceil(U*w,d),tail);
 return {upper:String(upper),belowSeven:upper<7n*U};
}
for(const [mode,omit,edge] of [["base",[],[]],["all",[640,768],[]],["640",[],[]],["768",[288],[]],["768",[384],[]],["768",[],[576]],["768",[],[960]]]) {
 const r=bound(mode,omit,edge);
 console.log(mode,omit,edge,r);
 if(!r.belowSeven)throw Error("A certified bound did not contradict seven units.");
}

const rest=BigInt(bound("all").upper);
console.log("Odd-source 192 absent from X:",String(rest),"over",String(U));
console.log("Odd-source 192 crosses X:",String(rest+U),"over",String(U));
if(rest+U>=9n*U)throw Error("The exterior cap does not close the crossing branch.");
