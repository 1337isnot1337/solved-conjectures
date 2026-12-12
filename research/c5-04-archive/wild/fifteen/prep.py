from pathlib import Path
def r(filename):return Path('../lp',filename).read_text()
def w(name,z):Path(name).write_text(z)
s=r('enum.cpp').replace('int N=12','int N=15').replace('c<(1<<b)','c<1').replace('pc(i)==6&&i&1','pc(i)==6')
s=s[:s.index(' V pp=')]+''' V pp={7,56,448,3584,28672};for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)pp.push_back(pp[i]|pp[j]);
 for(int mask=0;mask<32768;mask++){
  V w;
  for(int j=0;j<15;j++)if(mask>>j&1)w.push_back(pp[j]);
  fprintf(prob,"%d\\n",w.size()<=maxn?idx(w,false):-1);
 }
 return 0;
}
'''
w('enum.cpp',s)
w('tab.py',r('tab.py').replace('12','15'))
w('gram.cpp',r('gram.cpp').replace('if(pc(v)==6 && !(v&1))v^=ALL;',''))
w('g.py',r('g.py').replace('12,12','15,15').replace('462','5005').replace('220','455'))
w('l.py',r('l.py').split('def constraints')[0].replace('4096','32768').replace(' and (k==3 or i&1)',''))

