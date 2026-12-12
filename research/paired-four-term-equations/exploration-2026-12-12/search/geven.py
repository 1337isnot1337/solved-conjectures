exec(open('gh.py').read().split('for i,t in enumerate')[0])
d=Path('peven')
queries=['repo:'+r+' "2410.13758" OR "uncommon over the integers" OR "common over the integers" OR "365376" OR "Dong Mani Pham Tidor"' for r in ['1337isnot1337/solved-conjectures','the-omega-institute/trureturing','google-deepmind/formal-conjectures','lefttosolve2/open-math-agents','TheJustinSunPrize/awards']]
queries+=['"uncommon over the integers" OR "common over the integers" OR "Dong-Mani-Pham-Tidor" in:name,description,readme','"commonness" "linear equations" in:readme','"2410.13758" OR "symmetric linear equations" in:readme']
for i,t in enumerate(queries):
 query(f'gh{i}',f'search/{"repositories" if i>=5 else "issues"}?per_page=80&q='+quote(t))
 time.sleep(3)
