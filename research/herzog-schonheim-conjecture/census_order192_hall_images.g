# GAP/SmallGrp: prefilter the 1543 groups of order 192 before checking normal kernels.
# G/O_2(G) = S3 and nontrivial C3 action on the Frattini quotient are necessary
# for an S4 quotient (preimage of the Klein four is O_2(G)).
# For A4 the corresponding Sylow 2-subgroup is normal, and the C3 action
# is again nontrivial. Each surviving normal kernel is checked directly.
a4id:=IdGroup(AlternatingGroup(4));;
s4id:=IdGroup(SymmetricGroup(4));;
s3id:=IdGroup(SymmetricGroup(3));;
ca:=[];; cs:=[];;
for i in [1..NumberSmallGroups(192)] do
 g:=SmallGroup(192,i);;
 P:=PCore(g,2);;
 if Size(P)=64 or (Size(P)=32 and IdGroup(FactorGroup(g,P))=s3id) then
  F:=FrattiniSubgroup(P);;
  c:=GeneratorsOfGroup(SylowSubgroup(g,3))[1];;
  test:=Filtered(GeneratorsOfGroup(P),x->not Comm(x,c) in F);
  if Length(test)>0 then
   if Size(P)=64 then Add(ca,i);else Add(cs,i);fi;
  fi;
 fi;
od;
scan:=function(ids,ks,qid)
 local out,i,g,n;
 out:=[];
 for i in ids do
  g:=SmallGroup(192,i);
  n:=Number(NormalSubgroups(g),K->Size(K)=ks and IdGroup(FactorGroup(g,K))=qid);
  if n>0 then Add(out,[i,n]);fi;
 od;
 return out;
end;;
a:=scan(ca,16,a4id);;
b:=scan(cs,8,s4id);;
Print("A4 candidates ",Length(ca),", groups ",Length(a),", normal kernels ",Sum(a,x->x[2]),"\n");
Print("S4 candidates ",Length(cs),", groups ",Length(b),", normal kernels ",Sum(b,x->x[2]),"\n");
if [Length(ca),Length(a),Sum(a,x->x[2]),Length(cs),Length(b),Sum(b,x->x[2])]<>[70,70,138,86,86,102] then
 Error("unexpected GAP SmallGrp census");
fi;
Print("A4 ",a,"\nS4 ",b,"\n");
