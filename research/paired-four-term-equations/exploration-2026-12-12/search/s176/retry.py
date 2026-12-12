from pathlib import Path
import json,subprocess,sys,os
from urllib.parse import quote
p=Path('s176')
queries={'lee-r':'repos/LeeMarshall1113/ai-math-results/releases?per_page=100','lee-t':'repos/LeeMarshall1113/ai-math-results/git/trees/HEAD?recursive=1','omega-t':'repos/the-omega-institute/trureturing/git/trees/dev?recursive=1','gh4':'search/issues?per_page=100&q='+quote('repo:TheJustinSunPrize/awards "Erdős 176" OR "Erdos176" OR "progression discrepancy"'),'wg2':'search/issues?per_page=100&q='+quote('repo:lefttosolve2/open-math-agents "van der Waerden numbers" OR "Erdos176"'),'epsteam':'repos/lefttosolve2/open-math-agents/issues/1062','formalpr':'repos/google-deepmind/formal-conjectures/issues/8061','formalpr2':'repos/google-deepmind/formal-conjectures/issues/4693'}
for name,url in queries.items():
 if (p/name).exists():continue
 for _ in range(3):
  o=subprocess.run(['gh','api',url],capture_output=True)
  if not o.returncode:
   (p/name).write_bytes(o.stdout);print(name,len(o.stdout));break
 else: print(name, o.stderr[:95])
