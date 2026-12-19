exec(open('gh.py').read().split('for i,t in enumerate')[0])
d=Path('p854')
for i,t in enumerate(['repo:'+r+' "Erdős 854" OR "Erdos 854" OR "Erdos854" OR "A389839" OR "primorial gaps"' for r in ['1337isnot1337/solved-conjectures','the-omega-institute/trureturing','google-deepmind/formal-conjectures','lefttosolve2/open-math-agents','TheJustinSunPrize/awards']]+['"Erdos 854" OR "Erdos854" in:name,description,readme']):
 query(f'gh{i}',f'search/{"repositories" if i>=5 else "issues"}?per_page=80&q='+quote(t))
 time.sleep(3)
