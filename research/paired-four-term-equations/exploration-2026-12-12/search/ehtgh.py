exec(open('gh.py').read().split('for i,t in enumerate')[0])
d=Path('eht')
for i,t in enumerate(['repo:'+r+' "Erdős 616" OR "Erdos 616" OR "Erdos616" OR "local transversal" OR "small representing sets"' for r in ['1337isnot1337/solved-conjectures','the-omega-institute/trureturing','google-deepmind/formal-conjectures','lefttosolve2/open-math-agents','TheJustinSunPrize/awards']]+['"Erdos 616" OR "Erdos616" in:name,description,readme']):
 query(f'gh{i}',f'search/{"repositories" if i>=5 else "issues"}?per_page=80&q='+quote(t))
 time.sleep(3)
