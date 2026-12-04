// Exact rational ledger for the S4 closure. Run with Node.js.
const g=(a,b)=>b?g(b,a%b):a<0n?-a:a;
function F(a,b=1n){a=BigInt(a);b=BigInt(b);const c=g(a,b);return [a/c,b/c];}
const A=(x,y)=>F(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);
const S=(...vals)=>vals.reduce((t,f)=>A(t,Array.isArray(f)?f:F(f)),F(0));
const M=(a,r)=>F(a[0],a[1]*BigInt(r));
const lt=(a,b)=>a[0]*b[1]<b[0]*a[1];
const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const show=x=>x[0]+"/"+x[1];
const W=j=>S(F(3,4),F(-48,836*(2**j)));
const w=j=>S(F(15,4),F(2175-15*209,836*(2**j)));
function assert(check,label){if(!check)throw Error(label);}
const plus=S(F(15,32),M(w(5),6),M(w(0),96),-1);
const minus=S(F(7,16),M(w(5),6),M(w(1),48),F(-1,64),-1);
// The no-64 prefix consists of 4,8,16; 32 is already in the union.
assert(eq(minus,F(179,1672)),"initial no-64 budget");
const rays=S(F(-1,24),F(-1,48),F(-1,72),F(-1,96),F(-1,144),F(-1,192),F(-1,216));
const minusFinal=S(minus,rays);
assert(eq(minusFinal,F(1253,361152))&&lt(minusFinal,F(1,288)),"no-64 final budget");
const with72=S(plus,rays,F(-1,288));
assert(eq(with72,F(5641,722304))&&lt(with72,F(1,128)),"with-64 before the last two debits");
assert(lt(S(with72,F(-1,192)),F(1,384)),"force 144, 162 and 192");
const withFinal=S(with72,F(-1,256),F(-1,384));
assert(eq(withFinal,F(1877,1444608))&&lt(withFinal,F(1,720))&&lt(withFinal,F(1,640)),"with-64 final budget");
const h12ray36=S(M(W(4),36),F(1,10032),F(1,864),F(1,288),F(1,576));
assert(lt(h12ray36,F(1,36)),"index-36 arm including full high-2 tail");
const fine54=S(M(W(5),54),F(1,30096),F(1,432),F(2,1728));
assert(lt(fine54,F(1,54)),"index-54 finer arm including full high-2 tail");
const h12nine=S(M(W(4),36),F(-1,144),F(1,10032),F(1,576),F(1,72),F(1,864),F(-1,216));
assert(lt(h12nine,F(1,36)),"projected index-12 relative 9");
const h24nine=S(M(W(3),72),F(-1,288),F(1,10032),F(1,1152),F(1,144),F(-1,432),F(1,1728));
assert(eq(h24nine,S(F(1,72),F(-1,1152))),"projected index-24 relative 9");
const e96=S(M(W(1),96),F(1,768),F(1,10032));
assert(lt(e96,F(1,96)),"index-96 mask avoiding all special points");
const e96union=S(M(W(0),64),M(W(1),96),F(1,768));
assert(lt(e96union,F(1,48)),"union of index-96 and index-64 ray masks");
const ray144=S(M(W(2),144),F(1,3456),F(1,1152),F(1,10032));
assert(eq(ray144,S(F(1,144),F(-1,1728))),"final index-144 ray");
console.log("no-64 excess:",show(minusFinal),"with-64 excess:",show(withFinal),"final with-64 arm bound:",show(ray144));
