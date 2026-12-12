import sys,json,subprocess as sp, re
from pathlib import Path
sys.path.insert(0,'scripts')
import build_site as b
paths=[Path(f) for f in sp.check_output(['git','diff','--name-only','ff106c752','HEAD'],text=True).splitlines() if f.endswith('.md') and Path(f).exists()]
ok=fail=count=0
for p in paths:
 ast=b.read_markdown([str(p.resolve())])
 for node in b.nodes(ast['blocks']):
  if node.get('t')=='Math':
   tex=node['c'][1]
   tex=re.sub(r"\{\\rm\s+([^{}]+)\}", lambda m: "{\\mathrm{"+m.group(1)+"}}",tex)
   if r'{\bf1}' in tex:
    print('Predicted fix',p,flush=True)
    tex=tex.replace(r'{\bf1}',r'\mathbf{1}')
   node['c'][1]=b.portable_tags(tex)
 args=['pandoc','--from','json','--to','html5','--mathml','--wrap=none']
 proc=sp.run(args,input=json.dumps(ast),capture_output=True,text=True)
 if proc.returncode or proc.stderr or '<merror' in proc.stdout:
  fail+=1;print('Inspect',p,proc.stderr[:450],flush=True)
 else:
  ok+=1;count+=proc.stdout.count('<math')
print(ok,'pass',count,'formulas',fail,'fail')
