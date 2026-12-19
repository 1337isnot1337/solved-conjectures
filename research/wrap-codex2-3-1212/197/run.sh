#!/bin/bash
set -u
python3 screen.py >status 2>&1 &
python3 local.py >reg-check 2>&1 &
p="${PRINCIPALS_DIR:?set PRINCIPALS_DIR to a local public-source archive}"
rg -i -l 'Erd[oő]s.{0,6}197\b|197.{0,9}Erd[oő]s|3.permutable|two.set permutation|2609[.]02939|2608[.]12604|Davis.{0,12}Entringer' "$p/mathdb/Principia/MathDB" "$p/site-backup" >principia 2>perr &
for v in 1337isnot1337/solved-conjectures 'lefttosolve2/open-math-agents' 'google-deepmind/formal-conjectures' 'the-omega-institute/trureturing' 'conjectures-io/conjectures-contribution'; do
 for term in 'Erdos197' '"Erdős 197"' '"two-set permutation"' '"3-permutable"';do
  echo "$v $term"; gh api -XGET search/issues -f q="repo:$v $term" -f per_page=100 --jq '.total_count, (.items[]|[.number,.state,.title[:130]]|@tsv)'
 done
done > ghqueries 2> searcherrs &
for term in 'erdos-197' 'erdos197' '"two-set permutation"' '"3-permutable"';do
 gh api -XGET search/repositories -f q="$term" -f per_page=40 --jq '.total_count, (.items[]|[.full_name,.created_at,.description[:125]]|@tsv)'
done > repos 2>rerrs
wait
python3 - <<'PY'
import pymupdf as ft,glob
for f in glob.glob('*.pdf'):
 try:d=ft.open(f)
 except:continue
 open(f+'.txt','w').write('\n'.join(p.get_text() for p in d))
 if f=='source.pdf':d[8].get_pixmap(matrix=ft.Matrix(1.3,1.3)).save('source9.png')
PY
date -u >done
