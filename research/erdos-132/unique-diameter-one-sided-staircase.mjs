// Erdős #132 | Erdős dot 2 | Partial: the one-sided staircase case.
// With unique diameter and n+1 runner-up pairs, if one side of the
// diameter line has only one vertex in the tree R after deletion of
// the two middle-neighbor arcs, the THIRD length is rare. This is
// not a proof for arbitrary unique diameters or for unrestricted #132.
//
// Proof. Use the staircase notation of the earlier checkpoint.
// The singleton u is connected in R to every vertex of the other
// side V. Both diameter endpoints p,q are runner-up neighbors of u.
// Normalize runner-up length L=1, u=0, p=1, q=exp(i*d), 60<d<=180
// in degrees, after reflection if needed. Every v in V lies on the
// unit circle about u, and is within 1 of p and q. The two angular
// intervals of radius 60 about p and q meet only on [d-60,60];
// in particular d<=120. The p-neighbor among V is exactly v_+
// at angle 60, and the q-neighbor is v_- at angle gamma=d-60.
// For |V|=1 this implies d=120 and yields the earlier glued
// triangles case, where the third length has at most four pairs.
// Henceforth |V|>=2 and 0<gamma<60, with both endpoints present.
//
// Let r be the third length and K={u,p,q} union V. There are at
// most THREE occurrences of r in K: at most one from p to V and
// at most one from q to V by strict monotonicity of the chords;
// and at most one inside V since all V-chords are <1 and their
// only possible largest chord is between the angular extremes.
// There are no other candidates in K.
//
// A p-arc middle point b lies on the circle about p of radius 1
// between u and v_+. Thus b=1+exp(i*beta), 120<beta<180, and b has
// polar argument phi=beta/2 in (60,90) and radius 2*cos(phi).
// As v moves over the V arc, |b-v| strictly decreases with arg(v):
// the angle phi-arg(v) lies in (0,90) and strictly decreases.
// All these distances are <1 (b is an L-leaf and not a diameter
// endpoint), so if any is r it must be to v_-. The corresponding
// assertion for a q-leaf follows by reflection.
// No pair of arc leaves gives r by the earlier arc charging
// lemma. For the p-arc the only candidates in K are therefore
// u,q,v_-. Each can support at most one r pair on this arc by
// the same charging lemma: each is at distance 1 from exactly
// one of u,v_+ (for u use v_+, for the other two use u).
// So each arc contributes at most three r pairs.
//
// A SINGLE p-leaf cannot supply all three pairs. Otherwise it
// is the circumcenter of the equilateral triangle u,q,v_-,
// which has circumradius 1/sqrt(3), and its argument would be
// phi=gamma+30. Since it lies on the p-circle, its radius
// would also be 2*cos(phi); hence cos(phi)=1/(2*sqrt(3)) and
// cos(gamma)=cos(phi-30)=1/4+sqrt(11)/(4*sqrt(3))<5/6.
// But the core chord |p-v_-|^2=2-2*cos(gamma)>1/3 is <1, and
// exceeds r^2=1/3, contradicting that r is the largest below 1.
// Symmetry gives the same bound of two per q-leaf.
//
// Let ell be the number of deleted middle arc leaves. For ell
// equal to 0,1,2 the bounds on the full multiplicity of r are
// respectively 3,5,7, at most n=|K|+ell since |K|>=5. For ell=3
// the two arcs contribute at most five in total (a 2+1 split;
// if all on one arc, at most three); hence m(r)<=8<=n.
// For ell>=4 the six-incidence bound gives m(r)<=9<=n.
// This proves the claim, including all finite sizes in this
// infinite family. Staircases with at least two vertices on
// both sides remain untreated when the third label is in K.
//
// https://www.erdosproblems.com/132
// https://github.com/1337isnot1337/solved-conjectures/commit/5193bd669e00c8c152fb9de361ba796bcdda57fd
// https://github.com/1337isnot1337/solved-conjectures/commit/6ad74d23564f17d50122d4e31e5b166e29c21db2
//
// Numerical regression of monotonicity and the circumcenter gap,
// independent of the analytic proof. Run with node.
import assert from "node:assert/strict";
const z=a=>[Math.cos(a*Math.PI/180),Math.sin(a*Math.PI/180)];
const ds=([a,b],[c,d])=>(a-c)**2+(b-d)**2;
let steps=0;
for(let g=1;g<60;g++)for(let phi=61;phi<90;phi++){
 const b=z(phi).map(x=>2*z(phi)[0]*x);
 let d=ds(b,z(g));
 for(let v=g+1;v<=60;v++){const e=ds(b,z(v)); assert(e<d);d=e;++steps;}
}
const phi=Math.acos(1/(2*Math.sqrt(3)))*180/Math.PI;
assert(ds(z(0),z(phi-30))>1/3);
console.log({monotoneChordSteps:steps, circumcenterGapSquared:ds(z(0),z(phi-30))-1/3});
