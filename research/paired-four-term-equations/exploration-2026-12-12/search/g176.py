exec(open('gh.py').read().split('for i,t in enumerate')[0])
d=Path('p176')
for i,t in enumerate(['repo:'+r+' "Erdős 176" OR "Erdos 176" OR "Erdos176" OR "A398541" OR "progression discrepancy"' for r in ['1337isnot1337/solved-conjectures','the-omega-institute/trureturing','google-deepmind/formal-conjectures','lefttosolve2/open-math-agents','TheJustinSunPrize/awards']]+['"Erdos 176" OR "Erdos176" in:name,description,readme']):
 query(f'gh{i}',f'search/{"repositories" if i>=5 else "issues"}?per_page=80&q='+quote(t))
 time.sleep(3)
