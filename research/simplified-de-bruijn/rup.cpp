// Forward checker for clausal (DRUP) refutations.  Usage: rup FORMULA.cnf PROOF.drup
// Every added clause must follow by unit propagation; deletions are honoured except for unit clauses.
#include <algorithm>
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
int main(int argc,char**argv){
  if(argc!=3) return 2; ifstream f(argv[1]),p(argv[2]); string line; int n=0,m=0; bool done=false; long added=0;
  while(getline(f,line)){istringstream s(line); if(line[0]=='c') continue; if(line[0]=='p'){string a,b; s>>a>>b>>n>>m; val.assign(n+1,0); watch.resize(2*n+2); continue;}
    Clause c; int l; while(s>>l&&l) c.push_back(l); if(!done&&add(c)) done=true;}
  while(!done&&getline(p,line)){istringstream s(line); bool del=line[0]=='d'; if(del){string d; s>>d;} Clause c; int l; while(s>>l&&l) c.push_back(l);
    if(del){if(c.size()<2) continue; sort(c.begin(),c.end()); auto it=index_.find(c); if(it==index_.end()||it->second.empty()) continue; int id=it->second.back();
      bool reason=false; for(int x:db[id]) if(value(x)==1) reason=true; if(reason) continue;   // keep clauses that are true at the top level
      it->second.pop_back(); dead[id]=1; continue;}
    size_t base=trail.size(); bool conflict=false;
    for(int x:c){if(value(x)==1){conflict=true; break;} if(value(x)==0) assign(-x);}
    if(!conflict) conflict=propagate();
    while(trail.size()>base){val[abs(trail.back())]=0; trail.pop_back();} head=base;
    if(!conflict){printf("step %ld is NOT implied\n",added+1); return 1;}
    added++; if(add(c)) done=true;}
  printf(done?"VERIFIED: unsatisfiable, %ld proof steps checked\n":"NOT a refutation (%ld steps)\n",added); return done?0:1;}
