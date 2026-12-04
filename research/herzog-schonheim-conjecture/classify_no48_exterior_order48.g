# GAP 4, SmallGrp. Exterior Z/O of order 48 in Erdős #274 (no 48 at 128).
# Print GAP ID, number of index-eight subgroups, and all rows
# [degree-four image order, can stabilize a singleton parity fiber, can span both].
SizeScreen([100000,100000]);;
for ii in [1..NrSmallGroups(48)] do
  gg:=SmallGroup(48,ii);;
  if not IsNormal(gg,SylowSubgroup(gg,3)) then
    ss:=AllSubgroups(gg);;
    kk:=Filtered(ss,s->Size(s)=12);;
    hh:=Filtered(ss,s->Size(s)=24);;
    if Length(kk)>0 then
      rows:=Set(List(kk,k->[Index(gg,Core(gg,k)),
          Length(Filtered(hh,h->IsSubgroup(h,k)))>0,
          Length(Filtered(hh,h->not IsSubgroup(h,k)))>0]));;
      Print(ii," ",Length(Filtered(ss,s->Size(s)=6))," ",rows,"\n");
    fi;
  fi;
od;
QUIT;
