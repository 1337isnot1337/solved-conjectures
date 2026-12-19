import sys,subprocess,os
from pathlib import Path
sys.path.insert(0,str(Path('scripts').absolute()))
import check_lean_docs as doc
import check_github_math as math
fails=False
for f in sys.argv[1:]:
 path=Path(f); txt=path.read_text()
 errs=list(doc.check_document(Path.cwd(),path,txt))
 if errs:print(path,errs);fails=True
 err=math.check_document(txt)
 if err:print(path,err);fails=True
print("Checked",len(sys.argv)-1,"files")
sys.exit(fails)
