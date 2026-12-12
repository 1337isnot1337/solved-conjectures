exec(open('gh.py').read().split('for i,t in enumerate')[0])
d=Path('plim')
for i,t in enumerate(['repo:'+r+' "Costello Elvin" OR "Costello-Elvin" OR "2103.03350" OR "monochromatic solutions" OR "2410.13758"' for r in ['1337isnot1337/solved-conjectures','the-omega-institute/trureturing','google-deepmind/formal-conjectures','lefttosolve2/open-math-agents','TheJustinSunPrize/awards']]+['"Costello Elvin" OR "2103.03350" OR "Costello-Elvin" OR "2410.13758" in:name,description,readme']):
 query(f'gh{i}',f'search/{"repositories" if i>=5 else "issues"}?per_page=80&q='+quote(t))
 time.sleep(3)
