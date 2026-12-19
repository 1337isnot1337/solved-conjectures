: "${MATH_SOLUTIONS:?Set a path to a math-solutions checkout}"
GIT_OPTIONAL_LOCKS=0 git -C "$MATH_SOLUTIONS" grep -IinE '2109.02569|rsa.21120|threshold.*monochromatic tree|partite.*covering property|intersecting .-covers|covering graphs by monochromatic trees|Kor.ndi.{0,8}Sudakov|Helly-type results for hypergraphs' HEAD -- mathdb site-backup > princ-hits
r="${OMEGA_PROBLEMS:?Set a path to the trureturing Problems tree}"
if test -d "$r";then rg -il '2109.02569|rsa.21120|threshold.*monochromatic tree|partite.*covering property|intersecting .-covers|covering graphs by monochromatic trees|Kor.ndi.{0,8}Sudakov|Helly-type results for hypergraphs' "$r" >omega-hits;fi
wc -l *-hits
for r in the-omega-institute/trureturing lefttosolve2/open-math-agents google-deepmind/formal-conjectures TheJustinSunPrize/awards 1337isnot1337/solved-conjectures PrincipiaMathOrg/math-solutions;do
  for i in 0 1;do
   q='"2109.02569" OR "rsa.21120" OR "intersecting k-covers" OR "monochromatic trees" OR "Helly-type results for hypergraphs"';if test $i = 1;then q='"threshold for monochromatic" OR "transversal covers" OR "Bucic Korandi"';fi
   gh api -X GET search/issues -f q="repo:$r $q" -F per_page=100 > "ref-${r##*/}$i"
  done
done
