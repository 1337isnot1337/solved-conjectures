from q import *
import collections
ps={x['n']:x for x in map(json.loads,(d/'pulls.jsonl').read_text().splitlines())}
def info(n):return json.loads((d/f'c{n}.json').read_text())
def cc(n):return [c['body'] for c in info(n)['comments']['nodes']]
def art(n):return json.loads((d/f'p{n}.json').read_text())
def results(n):return {f.split('/')[1] for f in art(n)['files'] if f.startswith('results/')}
def state(n):
 z=info(n);return z.get('mergeStateStatus'),(z['commits']['nodes'][0]['commit']['statusCheckRollup'] or {}).get('state','no check')
if __name__=='__main__':
 pref={f.split('/')[1] for f in (d/'main-ls').read_text().splitlines() if re.fullmatch(r'results/[^/]+/README.md',f)}
 def before(x):
  return x and not x.startswith('#')
 print('directories in 1695',len(results(1695)))
 print('PR packages mirrored',sum(results(n) and int(results(n)<=results(1695)) or 0 for n in ps if n!=1695))
 for x in sorted(set([state(n) for n in ps])):
  ns=[n for n in ps if state(n)==x];print(x,len(ns),' '.join(map(str,ns))[:210])
 print('Full matches',[(n, sorted(results(n))[:2]) for n in ps if results(n) and results(n)<=pref and ps[n]['base']=='main'])
 print('Potential other completed claims:')
 for n,x in a.items():
  if n in ps:continue
  bodies=[x['b'] or '']+cc(n)
  if any(re.search(r'\b(?:complete (?:proof|resolution)|proved the conjecture|full (?:solution|proof|resolution)|resolved the|a (?:full|complete) (?:counterexample|disproof)|on main via)\b',s,re.I) for s in bodies[-2:]):
   if any(re.search(r'\b(remains open|remains unresolved|partial|not a full|no (new|complete|full)|not claimed|do not claim)\b',s,re.I) for s in bodies[-1:]):continue
   refs=set(int(q) for q in re.findall(r'(?:#|/pull/)(\d+)', ' '.join(bodies))) & ps.keys()
   if not refs:print(n,x['t'][:80],bodies[-1][:96].replace('\n',' '))
