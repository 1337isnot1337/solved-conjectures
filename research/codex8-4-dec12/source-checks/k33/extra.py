exec(open('sweep.py').read().split('with f.ThreadPoolExecutor')[0])
urls={n.split('/')[1]:'https://api.github.com/repos/'+n+'/git/trees/HEAD?recursive=1' for n in ('10m-u/open-problems-catalog','suvrit/count-ex-machina','graph-theory-AI/graph-conjectures','graph-theory-AI/Graph-Theory-LLM-Proofs','lefttosolve2/open-math-agents')}
urls.update({'omegadev':'https://api.github.com/repos/the-omega-institute/trureturing/git/trees/dev?recursive=1','omega':'https://trureturing.org/','claims':'https://www.erdosproblems.com/forum/thread/567/proof-claims','sponsor':'https://api.github.com/repos/TheJustinSunPrize/awards/git/trees/HEAD?recursive=1','hex33':'https://hexagonmath.org/api/v1/works?q=K3%2C3&per_page=100'})
with f.ThreadPoolExecutor(max_workers=3) as pool:list(pool.map(process,list(urls)))
for name in urls:
 f=p.Path(name)
 if f.exists():
  v=f.read_text()
  print(name,'truncated' if '"truncated": true' in v else '',re.findall(r'.{0,12}(?:erd[oő]s(?:problems)?[ _-]?567|size.linear|K_?\{?3,3|567\.lean|S096354830000078X).{0,68}',v,re.I)[:5])
