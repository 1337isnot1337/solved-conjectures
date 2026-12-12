import os, pathlib
d=pathlib.Path(os.environ['ST'])
s=(d/'reconcile.py').read_text()
s=s.replace("t=now();print('start',t,flush=True);(d/'start').write_text(t)","t=(d/'start').read_text();print('resuming',t,flush=True)")
s=s[:s.index('prs={};after=None')]+"""prs={int(k):v for k,v in json.loads((d/'gql.json').read_text()).items()}
o={x['number']:x for x in json.loads((d/'open.json').read_text())}
"""+s[s.index("delta=pages"):]
s=s.replace("a=get(ep+'&per_page=100&page='+str(i));res.extend(a)","""path=d/(ep.replace('/','_')+'-'+str(i)+'.json')
  if path.exists():a=json.load(path.open())
  else:
   a=get(ep+'&per_page=100&page='+str(i));path.write_text(json.dumps(a))
  res.extend(a)""")
exec(s)
