// Exact local skew check for the only reducible-unseen split profiles.
// Coordinates y2,z4,w4. Six-cycle z4 plus two w sites; the remaining
// two w sites transpose with y. Outside this set all motions involutory.
function run(){
 const n=10,range=n=>Array.from({length:n},(_,i)=>i);
 const perms=a=>a.length?a.flatMap((v,i)=>perms(a.filter((_,j)=>j!==i)).map(p=>[v,...p])):[[]];
 const y=[1,-1,0,0,0,0,0,0,0,0],z=[0,0,1,1,-1,-1,0,0,0,0],w=[0,0,0,0,0,0,1,1,-1,-1];
 const mul=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,x,k)=>s+x*B[k][j],0)));
 function rank(A){A=A.map(r=>r.map(BigInt));let k=0;
   for(let j=0;j<A[0].length;j++){let p=A.findIndex((r,i)=>i>=k&&r[j]!==0n);if(p<0)continue;
     [A[k],A[p]]=[A[p],A[k]];for(let i=k+1;i<A.length;i++){let t=A[i][j],u=A[k][j];if(t)A[i]=A[i].map((x,l)=>u*x-t*A[k][l]);}k++;
   }return k;
 }
 function reflect(v,den){return range(n).map(i=>range(n).map(j=>den*+(i===j)-v[i]*v[j]));}
 const out=[];
 for(const f of [-1,1]){
   const g=z.map((v,i)=>f*v-2*y[i]);
   const q1=mul(reflect(z,2),reflect(w,2)),q2T=mul(reflect(g,6),reflect(z,2));
   let count=0,r2=0;
   for(let i=6;i<10;i++)for(let j=i+1;j<10;j++){
     const l=[2,3,4,5,i,j],outside=[6,7,8,9].filter(u=>u!==i&&u!==j);
     for(const cyc of perms(l.slice(1)).map(c=>[l[0],...c]))for(const ws of [outside,outside.slice().reverse()]){
       const p=range(n);cyc.forEach((v,i)=>p[v]=cyc[(i+1)%6]);ws.forEach((v,i)=>{p[v]=i;p[i]=v;});
       const skew=q=>range(n).map(i=>range(n).map(j=>q[i][p[j]]-q[j][p[i]]));
       count++;if(rank(skew(q1))===2&&rank(skew(q2T))===2)r2++;
     }
   }
   out.push({f,count,r2});
 }
 if(out.some(x=>x.count!==1440||x.r2!==0))throw Error("unexpected split profile motion");
 return out;
}
if(typeof module!=="undefined")module.exports=run;
if(typeof require==="undefined"||require.main===module)console.log(JSON.stringify(run(),null,2));
