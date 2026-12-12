for ep in 'LeeMarshall1113/ai-math-results/releases?per_page=50' 'LeeMarshall1113/ai-math-results/git/trees/HEAD?recursive=1' 'the-omega-institute/trureturing/git/trees/dev' 'the-omega-institute/trureturing/git/trees/dev:Problems?recursive=1'; do
 name=$(echo "$ep"|tr '/?:=' '_'); gh api "repos/$ep" >"$name" 2>"$name.err"; echo "$name" $(wc -c < "$name"); head -c 105 "$name.err"
done
