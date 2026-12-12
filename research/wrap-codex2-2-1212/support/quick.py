from pathlib import Path
import sys,subprocess
sys.path.insert(0,str(Path.cwd()))
from scripts.check_lean_docs import check_document
paths=subprocess.check_output(['git','diff','--name-only',sys.argv[1],'HEAD']).decode().splitlines()
errors=[]
for name in paths:
 if name.endswith('.md'):
  p=Path(name);errors+=[(name,x) for x in check_document(Path.cwd(),p,p.read_text())]
print(len(paths),'changed,',len([q for q in paths if q.endswith('.md')]),'Markdown. Findings',errors[:9],flush=True)
if errors:sys.exit(1)
