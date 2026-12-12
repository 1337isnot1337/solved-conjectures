import fitz,glob
for file in ['ar1','ar2','survey']+[f.split('.')[0] for f in glob.glob('other*.res')]:
 try:
  doc=fitz.open(stream=open(file+'.res','rb').read(),filetype="pdf")
  open(file+'.txt','w').write('\n\n'.join(p.get_text() for p in doc))
 except Exception as e:print(file,e)
