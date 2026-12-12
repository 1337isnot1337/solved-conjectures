set -eu
cd "$CHECKOUT"
pat='2509[.]02561|small[- ]doubling sumsets|random Cayley graphs and random sumsets|alon.pham.*(cover|sumset)|covering.*sumsets|sumset.*shatter'
for h in origin/main origin/research;do echo "$h"; git grep --threads=1 -ilE "$pat" "$h" -- README.md HISTORY.md CONTENTS.md docs research results |cut -d/ -f1,2|sort -u|head -20 || true;done
rg --threads 1 -il "$pat" lean/.lake/packages/mathlib/Mathlib --glob '*.lean' || true
git -C "$PRINCIPIA" grep --threads=1 -iEl "$pat|Problem370105" HEAD -- 'mathdb/Principia/MathDB/Problem*.lean' 'site-backup/mathdb-*/*-solution.tex' |head -10 || true
cd "$P/prior"
rg -i --files-with-matches --no-ignore "$pat" ./*.json aday mathd marshalls open ture wiki | head -30 || true
for q in "repo:$R 2509.02561" "repo:$R sumset covering" "repo:$R Alon Pham sumsets" "repo:the-omega-institute/trureturing 2509.02561" "repo:the-omega-institute/trureturing random Cayley" "repo:lefttosolve2/open-math-agents 2509.02561" "repo:TheJustinSunPrize/awards sumsets" "repo:google-deepmind/formal-conjectures 2509.02561" "repo:LeeMarshall1113/ai-math-results cayley"; do echo "$q"; gh api -X GET search/issues -f q="$q" -F per_page=100 -q '[.total_count,([.items[]|[.number,.title]]|.[0:6])]' || true;done
for q in '"2509.02561" in:readme' 'covering sumsets' 'Alon Pham sumsets in:readme'; do echo "$q";gh api -X GET search/repositories -f q="$q" -q '[.total_count,[.items[].full_name][:10]]'|| true; done
