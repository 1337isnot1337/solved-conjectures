# Run with GAP and transgrp.
LoadPackage("transgrp");;
DegreeSixRow := function(i)
  local g, n, r, d;
  g := TransitiveGroup(6,i);
  n := Size(g);
  if n mod 16 = 0 then return; fi;
  # In the soluble images only 2 and 3 occur, so the odd part of the
  # Fitting subgroup is the odd radical. The three other images are
  # A5, S5 and A6 and have trivial odd radical.
  r := Size(FittingSubgroup(g));
  while r mod 2 = 0 do r := r/2; od;
  d := DerivedSeriesOfGroup(g);
  Print(i," ",n," ",StructureDescription(g)," ",r," ",
        StructureDescription(d[Length(d)]),"\n");
end;;
for i in [1..NrTransitiveGroups(6)] do DegreeSixRow(i); od;
