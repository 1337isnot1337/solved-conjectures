
SizeScreen([100000,10000]);;
s4:=SymmetricGroup(3);;
good:=0;;
for i in [1..NumberSmallGroups(96)] do
 g:=SmallGroup(96,i);
 ns:=Filtered(NormalSubgroups(g),N->Size(N)=16);
 maps:=[];
 for n in ns do
  ep:=NaturalHomomorphismByNormalSubgroup(g,n);
  if IdGroup(Image(ep))=IdGroup(s4) then Add(maps,ep);fi;
 od;
 if Length(maps)>0 then
  good:=good+1;
  el:=Concatenation([One(g)],Filtered(AsList(g),x->x<>One(g)));
  gen:=GeneratorsOfGroup(g);
  # Right actions of generators, enough to reconstruct multiplication.
  perms:=List(gen,s->List(el,x->Position(el,x*s)-1));
  classes:=List(maps,ep->List(el,x->Position(AsList(Image(ep)),Image(ep,x))-1));
  # Identify the preimage of a point stabilizer for each quotient map.
  anchors:=[];
  for ep in maps do
   iso:=IsomorphismGroups(Image(ep),s4);
   Add(anchors,List(el,x->1^Image(iso,Image(ep,x))=1));
  od;
  Print("P396 ",[i,perms,classes,anchors],"\n");
 fi;
od;
Print("COUNT ",good,"\n");
QUIT;
