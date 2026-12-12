from pathlib import Path
import sys,os,difflib
sys.path.insert(0,os.getcwd())
from scripts.check_lean_docs import ROOT,check_document,repair_document
for name in sys.argv[1:]:
 p=Path(name);s=p.read_text();issues=list(check_document(ROOT,p,s));print(name,len(issues),issues[:10]);s1=repair_document(s)
 if s!=s1: print('\n'.join(difflib.unified_diff(s.splitlines(),s1.splitlines(),n=0))[:950])
