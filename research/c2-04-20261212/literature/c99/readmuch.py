from prior import *
p0="amazing-source/conway99-c1"
for n,repo in [('c1',p0),('yl','YesterdaysLemon/conway-99-research'),('wurepo','zxcipo753/conway99-symmetry-free-exclusions')]:
 run({n+'tree':'gh repos/'+repo+'/git/trees/HEAD?recursive=1'})
 if not (b/(n+'tree')).exists():continue
 v=json.load(open(b/(n+'tree')))
 print(n,len(v['tree']),v.get('truncated'))
 if n=='c1':
  run({'fr-'+d['path'].split('/')[-1]:'https://raw.githubusercontent.com/'+repo+'/'+v['sha']+'/'+d['path'] for d in v['tree'] if d['path'].startswith('notes/') and d['path'].endswith('.md')})
