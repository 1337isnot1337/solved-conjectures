import sys
import pymupdf as f
z=f.open('sources/bcs4',filetype='pdf')
for k in [25,26]:
 p=z[k]; obj=p.get_drawings()
 print(k,p.get_text()[:35],len(obj),p.get_images()[:1])
 if len(obj)>12:
  import collections
  print(collections.Counter((d['type'],str(d['color']),str(d['fill']),len(d['items']))for d in obj).most_common(8))
  print([(d['type'],*[round(e,2)for e in d['rect']])for d in obj[:6]])
