from bandsrun import *
from smallatom import tight_atoms
for n,typ in [(15,(8,)),(15,(4,2,2)),(15,(2,)*4),(21,(11,)),(27,(14,)),(33,(17,))]:
 try:
  val,sy,p=trial(n,n-3,typ,9,'E',3)
 except Exception as e:
  import traceback
  traceback.print_exc()
