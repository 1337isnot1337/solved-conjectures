set -eu
cd "$CHECKOUT"
pat='1808[.]01215|340004|wp[-_]representation|apex crown|1501[.]07108|1705[.]05924|2609[.]35842|0810[.]0310|word[- ]?(representable|representability|representation)|semi[- ]?transitive orientation|kitaev.*representation number|10[.]37236/12806'
for h in origin/main origin/research;do echo "$h"; git grep --threads=1 -ilE "$pat" "$h" -- README.md HISTORY.md CONTENTS.md docs research results |cut -d/ -f1,2|sort -u|head -20 || true;done
rg --threads 1 -il "$pat" lean/.lake/packages/mathlib/Mathlib --glob '*.lean' || true
git -C "$PRINCIPIA" grep --threads=1 -iEl "$pat|RepresentationNumber" HEAD -- 'mathdb/Principia/MathDB/Problem*.lean' 'site-backup/mathdb-*/*-solution.tex' |head -10 || true
cd "$P/prior"
rg -i --files-with-matches --no-ignore "$pat" ./*.json aday mathd marshalls open ture wiki | head -30 || true
for q in "repo:$R 1501.07108" "repo:$R word representable graphs" "repo:$R Kitaev representation number" "repo:the-omega-institute/trureturing 1501.07108" "repo:the-omega-institute/trureturing word-representable" "repo:lefttosolve2/open-math-agents 1501.07108" "repo:TheJustinSunPrize/awards word-representable" "repo:google-deepmind/formal-conjectures 1501.07108" "repo:LeeMarshall1113/ai-math-results word-representable"; do echo "$q"; gh api -X GET search/issues -f q="$q" -F per_page=100 -q '[.total_count,([.items[]|[.number,.title]]|.[0:6])]' || true;done
for q in '"1501.07108" in:readme' 'word-representable graphs' 'Kitaev representation number in:readme'; do echo "$q";gh api -X GET search/repositories -f q="$q" -q '[.total_count,[.items[].full_name][:10]]'|| true; done
