def edges(code):
 n=ord(code[0])-63
 flags=''.join(f'{ord(ch)-63:06b}' for ch in code[1:])
 return [(j,i) for b,(j,i) in zip(flags,((j,i) for i in range(n) for j in range(i))) if b=='1']
def dsc(line):
 s,*p=line.split(); p=[int(x) for x in p]; n=ord(s[0])-63
 e=edges(s)
 return s,' '.join(str(i)+str(j) for i,j in e),','.join(''.join(str(i) for i,x in enumerate(p[:4]) if x>>v&1==0) for v in range(n))
if __name__=='__main__':
 vis=set()
 for line in open('seeds'):
  s,e,p=dsc(line)
  if s not in vis:
   vis.add(s);print(s,e,p)
