# Run with GAP and transgrp.
LoadPackage("transgrp");;
DegreeSixRow := function(i)
  local g, n, normal, odd, r, d;
  g := TransitiveGroup(6,i);
  n := Size(g);
  if n mod 16 = 0 then return; fi;
  normal := List(ConjugacyClassesSubgroups(g),Representative);
  odd := Filtered(normal,h -> Size(h) mod 2 = 1 and IsNormal(g,h));
  r := Maximum(List(odd,Size));
  d := DerivedSeriesOfGroup(g);
  Print(i," ",n," ",StructureDescription(g)," ",r," ",
        StructureDescription(d[Length(d)]),"\n");
end;;
for i in [1..NrTransitiveGroups(6)] do DegreeSixRow(i); od;
