from pathlib import Path
def read(n):return Path('../lp/'+n).read_text()
def save(n,s):Path(n).write_text(s)
s=read('enum.cpp').replace('b+=pc(u)==6','b+=(u>ALL)').replace('c<(1<<b)','c<1').replace('if(pc(i)==6&&i&1)sets[1].push_back(i);','if(pc(i)==3)sets[1].push_back(i+4096);')
s=s.replace('V w=u;w.push_back(v);','if(find(u.begin(),u.end(),v^4096)!=u.end()){fprintf(ext," -1");continue;}V w=u;w.push_back(v);')
s=s[:s.index(' V pp=')]+''' V pp={7,56,448,3584};
 for(int a=0;a<=4;++a)for(int b=0;a+b<=4;++b){
 V w;
 for(int j=0;j<a+b;++j)w.push_back(pp[j]+(j>=a?4096:0));
 fprintf(prob,"%d %d %d\\n",a,b,idx(w,false));
 }
 return 0;
}
'''
save("enum.cpp",s)
s=read('tab.py').replace('C=[(0,0),(0,3),(0,6),(3,3),(3,6),(6,6)]','C=[(0,0),(0,3),(0,4),(3,3),(3,4),(4,4)]').replace('range(min(a,b)+1) if not(a==b==c and a) for t in ssyt(sh,(12-a-b+c,a-c,b-c,c))','range(3 if a else 1) for t in ssyt(sh,(12-(3 if a else 0)-(3 if b else 0)+c,(3 if a else 0)-c,(3 if b else 0)-c,c))')
save("tab.py",s)
s=read("gram.cpp").replace('int get(U key){','int get(U key,Tab t1,Tab t2){\n int code=(t1.a==4)+2*(t1.b==4)+4*(t2.a==4)+8*(t2.b==4);\n auto& known=cache[code];').replace('unordered_map<U,int> known;', 'unordered_map<U,int> known,cache[16];')
s=s.replace('for(int v:z)if(v){','for(int l=0;l<4;l++)if(z[l]){ int v=z[l]+(code>>l&1)*4096;').replace('assert(pc(v)==3||pc(v)==6);','if(find(u.begin(),u.end(),v^4096)!=u.end()){known[key]=-1;return -1;}').replace('val[get(k)]','val[get(k,tabs[i],tabs[j])]').replace('for(auto [ind,c]:val)if(c)','for(auto [ind,c]:val)if(c&&ind>=0)')
save("gram.cpp",s)
