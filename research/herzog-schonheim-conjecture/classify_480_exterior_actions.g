# Run with GAP and its transgrp package.
LoadPackage("transgrp");;
CheckImage := function(ii)
  local g, n, p, c, h, d;
  g := TransitiveGroup(10, ii);
  n := Size(g);
  if (Factorial(10)/7) mod n <> 0 or n mod 16 = 0 then return; fi;
  p := Stabilizer(g, 1);
  c := List(ConjugacyClassesSubgroups(g), Representative);
  if ForAny(c, h -> Index(g,h) = 2 and IsSubgroup(h,p)) then return; fi;
  Print("IMAGE ", ii, " ", n, " ", IsPrimitive(g,[1..10]), " ", StructureDescription(g), "\n");
  for h in c do
    d := Index(g,h);
    if 6 mod d = 0 then
      Print("  INDEX ", d, " ORBITS ", List(Orbits(h,[1..10]),Length), "\n");
    fi;
  od;
end;;
for ii in [1..NrTransitiveGroups(10)] do CheckImage(ii); od;
