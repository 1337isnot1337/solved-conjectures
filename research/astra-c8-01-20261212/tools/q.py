import json,os,re,sys
from pathlib import Path
d=Path(os.environ['d']); a={x['n']:x for x in map(json.loads, (d/'open.jsonl').read_text().splitlines())}
if __name__=='__main__':
 for i,x in a.items():
  if len(sys.argv)>1 and sys.argv[1].isnumeric():
   if str(i) in sys.argv[1:]:print(i,x['t'],x['u'],x['c'],(x['b'] or '')[:4800])
  elif len(sys.argv)<2 or re.search(sys.argv[1],x['t'],re.I):print(i,'P' if x['pr'] else 'I',x['u'][5:10],x['c'],x['t'][:115])
