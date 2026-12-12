base=prior-repos
rg --threads 1 -il 'monochromatic.{0,25}sail|unavoidable.{0,40}Steiner|Steiner.{0,45}sail|S.rk.zy.{0,50}sail|Granath.{0,15}Gy.rf.s' "$base"/{math-solutions/{mathdb/Principia/MathDB,site-backup},ai-math-results/results,trureturing/Problems} > priormatches; wc -l priormatches; head priormatches
