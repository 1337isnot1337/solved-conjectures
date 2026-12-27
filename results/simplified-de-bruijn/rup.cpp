// Forward checker for clausal (DRUP) refutations.  Usage: rup FORMULA.cnf PROOF.drup
// Every added clause must follow by unit propagation; deletions are honoured except for unit clauses.
// Both files are read and validated in full first.  A record is a list of nonzero literals ended by the token 0; it may span lines,
// blank lines and lines starting with the token "c" are skipped, and anything else malformed is an error.
// Exit status: 0 verified, 1 not verified, 2 malformed input or wrong usage.
#include <algorithm>
#include <charconv>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
typedef vector<int> Clause;
static vector<Clause> db; static vector<char> dead; static vector<vector<int>> watch; static vector<signed char> val; static vector<int> trail; static size_t head=0;
static map<Clause,vector<int>> index_;
static size_t W(int l){return 2*abs(l)+(l<0);}
static int value(int l){return l>0?val[l]:-val[-l];}
static void assign(int l){val[abs(l)]=l>0?1:-1; trail.push_back(l);}
static bool propagate(){                                           // true on conflict
  while(head<trail.size()){int f=-trail[head++]; vector<int>&w=watch[W(f)]; size_t k=0;
    for(size_t i=0;i<w.size();i++){int c=w[i]; if(dead[c]) continue; Clause&C=db[c]; if(C[0]==f) swap(C[0],C[1]);
      if(value(C[0])==1){w[k++]=c; continue;}
      bool moved=false; for(size_t j=2;j<C.size();j++) if(value(C[j])!=-1){swap(C[1],C[j]); watch[W(C[1])].push_back(c); moved=true; break;}
      if(moved) continue;
      w[k++]=c; if(value(C[0])==-1){for(i++;i<w.size();i++) w[k++]=w[i]; w.resize(k); return true;}
      assign(C[0]);}
    w.resize(k);}
  return false;}
static bool add(Clause c){                                         // permanent; true if the formula is refuted
  sort(c.begin(),c.end()); c.erase(unique(c.begin(),c.end()),c.end()); Clause key=c;
  if(c.empty()) return true;
  stable_partition(c.begin(),c.end(),[](int l){return value(l)!=-1;});
  if(value(c[0])==-1) return true;
  if(c.size()==1||value(c[1])==-1){if(value(c[0])==0) assign(c[0]);}  // unit under the permanent assignment
  if(c.size()>1){int id=db.size(); db.push_back(c); dead.push_back(0); watch[W(c[0])].push_back(id); watch[W(c[1])].push_back(id); index_[key].push_back(id);}
  return propagate();}
[[noreturn]] static void bad(const string&file,long line,const string&why){fprintf(stderr,"MALFORMED %s:%ld: %s\n",file.c_str(),line,why.c_str()); exit(2);}
static bool number(const string&t,long&x){auto r=from_chars(t.data(),t.data()+t.size(),x); return r.ec==errc()&&r.ptr==t.data()+t.size();}
struct Record{bool del; Clause c;};
// The formula has a header "p cnf VARIABLES CLAUSES"; the proof has none and may mark deletions with "d".
static vector<Record> read(const string&file,bool formula,int&n){
  ifstream in(file); if(!in) bad(file,0,"cannot open"); vector<Record> out; string line,t; long no=0,m=-1; bool open=false; Record r{false,{}};
  while(getline(in,line)){no++; istringstream s(line); bool first=true;
    while(s>>t){bool start=first; first=false;
      if(start&&t=="c") break;
      if(formula&&start&&t=="p"){string kind,a,b,extra; long v=0; if(m>=0) bad(file,no,"second header");
        if(!(s>>kind>>a>>b)||(s>>extra)||kind!="cnf"||!number(a,v)||!number(b,m)||v<0||v>100000000||m<0) bad(file,no,"bad header");
        n=int(v); break;}
      if(formula&&m<0) bad(file,no,"clause before the header");
      if(!formula&&!open&&t=="d"){r.del=open=true; continue;}
      long x; if(!number(t,x)) bad(file,no,"not an integer: "+t);
      if(t=="0"){out.push_back(r); r=Record{false,{}}; open=false; continue;}
      if(x==0||x>n||x<-long(n)) bad(file,no,"literal out of range: "+t);
      r.c.push_back(int(x)); open=true;}}
  if(in.bad()||!in.eof()) bad(file,no,"read error");
  if(open) bad(file,no,"last record has no terminating 0");
  if(formula&&m<0) bad(file,no,"no header");
  if(formula&&long(out.size())!=m) bad(file,no,"header says "+to_string(m)+" clauses, found "+to_string(out.size()));
  return out;}
int main(int argc,char**argv){
  if(argc!=3){fprintf(stderr,"usage: rup FORMULA.cnf PROOF.drup\n"); return 2;}
  int n=0; vector<Record> formula=read(argv[1],true,n),proof=read(argv[2],false,n); bool done=false; long added=0;
  val.assign(n+1,0); watch.resize(2*size_t(n)+2);
  for(auto&r:formula) if(add(r.c)){done=true; break;}
  for(auto&r:proof){if(done) break; Clause&c=r.c;
    if(r.del){if(c.size()<2) continue; sort(c.begin(),c.end()); c.erase(unique(c.begin(),c.end()),c.end()); auto it=index_.find(c); if(it==index_.end()||it->second.empty()) continue; int id=it->second.back();
      bool reason=false; for(int x:db[id]) if(value(x)==1) reason=true; if(reason) continue;   // keep clauses that are true at the top level
      it->second.pop_back(); dead[id]=1; continue;}
    size_t base=trail.size(); bool conflict=false;
    for(int x:c){if(value(x)==1){conflict=true; break;} if(value(x)==0) assign(-x);}
    if(!conflict) conflict=propagate();
    while(trail.size()>base){val[abs(trail.back())]=0; trail.pop_back();} head=base;
    if(!conflict){printf("step %ld is NOT implied\n",added+1); return 1;}
    added++; if(add(c)) done=true;}
  printf(done?"VERIFIED: unsatisfiable, %ld proof steps checked\n":"NOT a refutation (%ld steps)\n",added); return done?0:1;}
