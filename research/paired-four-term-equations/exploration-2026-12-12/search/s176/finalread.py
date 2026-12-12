import re,json,glob
from pathlib import Path
p=Path('s176')
for f in ('omega-t','lee-t','lee-r','epsteam','formalpr','formalpr2','wg2'):
 t=json.load(open(p/f))
 if 'tree'in t:
  print(f,len(t['tree']),t['truncated'],[x['path']for x in t['tree']if re.search(r'van.?der.?waerden|Erd[oő]s[\s_/.-]*176\b|A398541|proportional.discrep',x['path'],re.I)][:9])
 elif 'items'in t:print(f,t['total_count'],[x['title'][:44]for x in t['items']][:9])
 elif isinstance(t,dict):print(f,t['title'],(t.get('body')or'')[:348])
 else:print(f,len(t),[x['name'][:42] for x in t])
for f in glob.glob('ehs/*.tree'):
 t=json.load(open(f));print(f,[x['path']for x in t['tree'] if re.search(r'van.?der.?waerden|Erd[oő]s[\s_/.-]*176\b|A398541|proportional.discrep',x['path'],re.I)][:3])
print('OpenAI',[(m.start(),m.group(0)[:95])for m in re.finditer(r'(?i).{0,30}van der Waerden.{0,60}',(p/'openai').read_text())][:8])
