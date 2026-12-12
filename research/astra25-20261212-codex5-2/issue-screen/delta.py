import grab,json
from pathlib import Path
d=Path(__file__).parent
op=json.load(open(d/'open.json'));old={x['number']:x for x in json.load(open(d.parent/'c2b'/'open.json'))};before=json.load(open(d.parent/'c2b'/'comments.json'))
todo=[x for x in op if x['number'] not in old or any(x[z]!=old[x['number']][z] for z in ['comments','updated_at'])]
print('refresh',len(todo),flush=True)
c=d/'open.json';q=d/'changed.json'
q.write_text(json.dumps(todo));c.rename(d/'everything.json');c.write_text(q.read_text())
try: grab.getcomments()
finally:
 (d/'everything.json').replace(c)
out={str(x['number']):before.get(str(x['number']),[]) for x in op if x['comments']}
out.update(json.load(open(d/'comments.json')))
(d/'comments.json').write_text(json.dumps(out,ensure_ascii=False))
print('total',len(out),sum(map(len,out.values())),flush=True)
grab.prstate()
