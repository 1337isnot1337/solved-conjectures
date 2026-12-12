exec(open('gh.py').read().split('for i,t in enumerate')[0])
d=Path('s176')
for i,t in enumerate(['repo:'+r+' "Erdős 176" OR "Erdos 176" OR "Erdos176" OR "A398541" OR "progression discrepancy"' for r in ['1337isnot1337/solved-conjectures','the-omega-institute/trureturing','google-deepmind/formal-conjectures','lefttosolve2/open-math-agents','TheJustinSunPrize/awards']]+['"Erdos 176" OR "Erdos176" in:name,description,readme']):
 query(f'gh{i}',f'search/{"repositories" if i>=5 else "issues"}?per_page=80&q='+quote(t))
 time.sleep(3)
for i,r in enumerate(["1337isnot1337/solved-conjectures","the-omega-institute/trureturing","lefttosolve2/open-math-agents","TheJustinSunPrize/awards","google-deepmind/formal-conjectures",""]):
 t=('repo:'+r+' "superexponential" "Waerden" OR "van der Waerden numbers"') if r else 'van der Waerden superexponential in:name,description,readme'
 query(f'wg{i}',f'search/{"repositories" if not r else "issues"}?per_page=80&q='+quote(t));time.sleep(3)
for key,query_string in [('omega','repos/the-omega-institute/trureturing/git/trees/dev?recursive=1'),('lee','repos/leemarshall/ai-math-results/releases?per_page=50'),('formal','repos/google-deepmind/formal-conjectures/contents/FormalConjectures/ErdosProblems/176.lean'),('rohan','repos/rohanarun/van-der-waerden-refinement/commits?per_page=10')]:query(key,query_string)
