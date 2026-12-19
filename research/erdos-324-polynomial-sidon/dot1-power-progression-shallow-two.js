// Exact mixed-difference valuations at 2, including gaps ≡2 mod 4.
const val=n=>{if(n===0n)throw Error("zero");let k=0;while(n%2n===0n){k++;n/=2n;}return k;};
let checks=0,tEven=0,tOdd=0,evenExponent=0;
for(let e=2n;e<=27n;e++)for(let a=1n;a<=23n;a+=2n)
for(let h=2n;h<=48n;h+=2n)for(let l=h+2n;l<=64n;l+=2n){
 const m=(a+h+l)**e-(a+h)**e-(a+l)**e+a**e,t=a+(h+l)/2n;
 const expect=val(h)+val(l)+(e%2n?val(e-1n)+val(t):val(e));
 if(val(m)!==expect)throw Error([a,e,h,l].join(","));
 if(e%2n){if(t%2n)tOdd++;else tEven++;}else evenExponent++;
 checks++;
}
console.log({checks,tEven,tOdd,evenExponent});

