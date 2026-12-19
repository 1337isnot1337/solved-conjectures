exec(open('gh.py').read().split('for i,t in enumerate')[0])
d=Path('unit168')
for i,t in enumerate(['repo:'+r+' "Erdős 168" OR "Erdos 168" OR "Erdos168" OR "A386439" OR "2612.11149"' for r in ['1337isnot1337/solved-conjectures','the-omega-institute/trureturing','google-deepmind/formal-conjectures','lefttosolve2/open-math-agents','TheJustinSunPrize/awards']]+['"Erdos 168" OR "Erdos168" in:name,description,readme']):
 query(f'gh{i}',f'search/{"repositories" if i>=5 else "issues"}?per_page=80&q='+quote(t))
 time.sleep(3)
