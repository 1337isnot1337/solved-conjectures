: "${MATH_SOLUTIONS:?Set a path to a math-solutions checkout}"
GIT_OPTIONAL_LOCKS=0 git -C "$MATH_SOLUTIONS" grep -IinE 'Erd.{1,3}s.{0,14}616\b|Hajnal.{0,8}Tuza|ocal constraints ensuring|91.90074|localTransversalBound' HEAD -- mathdb site-backup > princ-hits
r="${OMEGA_PROBLEMS:?Set a path to the trureturing Problems tree}"
if test -d "$r";then rg -il 'Erd.{1,3}s.{0,12}616\b|Hajnal.{0,8}Tuza|ocal constraints ensuring|91.90074|localTransversalBound' "$r" >omega-hits;fi
wc -l *-hits
for r in google-deepmind/formal-conjectures TheJustinSunPrize/awards 1337isnot1337/solved-conjectures PrincipiaMathOrg/math-solutions;do
  for i in 0 1;do
   q='"Erdos 616" OR "Erdős 616" OR "erdos_616" OR "Erdos616" OR "problem 616"';if test $i = 1;then q='"local constraints ensuring" OR "small representing sets" OR "local transversal"';fi
   gh api -X GET search/issues -f q="repo:$r $q" -F per_page=100 > "ref-${r##*/}$i"
  done
done
for r in LeeMarshall1113/ai-math-results rjwalters/lean-genius lefttosolve2/open-math-agents vibemathing/problem-um-ep-616-erd-s-problem-616-131f8e50;do gh api "repos/$r/git/trees/HEAD?recursive=1" --jq '.tree[].path' >"ref-${r##*/}";done
