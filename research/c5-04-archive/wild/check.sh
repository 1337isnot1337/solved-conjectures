base=prior-repos
rg --threads 1 -il 'wild.?number|colour.?connecting.?set|color.?connecting.?set|2610.22142|Dawkins.{0,15}Nappo' "$base"/{math-solutions/{mathdb/Principia/MathDB,site-backup},ai-math-results/results,trureturing/Problems} > priormatches; wc -l priormatches; head priormatches
