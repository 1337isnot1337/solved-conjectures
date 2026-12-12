python3 extra.py >extra.log 2>&1 &
for term in '"Erdos 197"' '"Erdős 197"' '"two-set permutation"' '2609.02939';do
 gh api -XGET search/issues -f q="repo:TheJustinSunPrize/awards $term" -f per_page=100 --jq '.total_count, (.items[]|[.number,.state,.title[:110]]|@tsv)'
done >jsp 2>jsperr
wait
python3 report.py >hits
date -u
