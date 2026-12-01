import assert from 'node:assert/strict';
// Exact slack certificates for the cluster-separation proof, Erdős #132.
const q=(a,b=1)=>[BigInt(a),BigInt(b)];
const add=([a,b],[c,d])=>[a*d+b*c,b*d],sub=([a,b],[c,d])=>[a*d-b*c,b*d];
const mul=([a,b],[c,d])=>[a*c,b*d],sq=x=>mul(x,x);
const lt=([a,b],[c,d])=>a*d<b*c;
const lo=q(6180,10000),hi=q(6181,10000),L=q(763,2000);
assert(lt(q(149,1024),sq(L)));
assert(lt(L,sub(q(1),hi))); // path-to-central lens separation
assert(lt(L,add(q(13,250),q(9,25)))); // E-to-lens lower bound
assert(lt(L,sub(q(6,7),q(91,250)))); // Q-to-lens lower bound
assert(lt(sq(q(9,25)),sub(sq(lo),q(1,4)))); // s > 0.36
assert(lt(sub(q(1),sq(mul(add(q(1),lo),q(1,2)))),sq(q(3,5)))); // t < 0.6
assert(lt(sq(q(6,7)),q(3,4))); // sqrt(3)/2 > 6/7
assert(lt(sq(L),add(sq(sub(q(6,7),q(3,5))),sq(q(3,10))))); // Q-to-a,d
assert(lt(add(sq(q(123,80)),q(1,4)),add(q(2),lo))); // explicit slack for no-P4 case
console.log('9 exact cluster-separation and continuity-slack inequalities passed');
