// Exact, local memoization for the CLI calls made by scripts/build_site.py.
// Cache only successful warning-free conversions / path history queries.
#include <openssl/sha.h>
#include <unistd.h>
#include <sys/wait.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <string>
#include <cstring>
#include <cstdio>
#include <cstdlib>
#include <cassert>
using namespace std;
static void copy_fd(int in,int out){
 char b[32768];for(;;){
   ssize_t n=read(in,b,sizeof b);if(n==0)return;if(n<0)_exit(118);
   ssize_t p=0;while(p<n){ssize_t sz=write(out,b+p,n-p);if(sz<1)_exit(118);p+=sz;}
 }}
int main(int argc,char**argv){
 string name(argv[0]);bool isgit=(name.substr(name.find_last_of('/')+1)=="git");
 const char *bin=getenv(isgit?"LOCAL_GIT_EXE":"LOCAL_PANDOC_EXE");
 if(!bin||!getenv("LOCAL_MEMO_DIR"))return 117;
 auto unmodified=[&](){argv[0]=const_cast<char*>(bin);execv(bin,argv);_exit(117);};
 bool material=false,input=false;
 if(isgit){
  if(!(argc==8&&string(argv[1])=="-C"&&string(argv[3])=="log"&&string(argv[4])=="-1"
     &&string(argv[5])=="--format=%cI"&&string(argv[6])=="--"&&getenv("LOCAL_HEAD")))unmodified();
 } else {
  if(argc==6&&string(argv[1])=="--from"&&string(argv[3])=="--to"&&string(argv[4])=="json")material=true;
  else if(argc==7&&string(argv[1])=="--from"&&string(argv[2])=="json"&&string(argv[3])=="--to"&&string(argv[4])=="html5"&&string(argv[5])=="--mathml"&&string(argv[6])=="--wrap=none")input=true;
  else unmodified();
 }
 SHA256_CTX s;SHA256_Init(&s);
 auto add=[&](const string &z){SHA256_Update(&s,z.c_str(),z.size()+1);};
 add(bin);for(int i=1;i<argc;i++)add(argv[i]);
 add(isgit?getenv("LOCAL_HEAD"):getenv("LOCAL_PANDOC_HASH"));
 if(getenv("LANG"))add(getenv("LANG"));
 FILE *fin=nullptr;
 if(input||material){
  int fd=input?0:open(argv[5],O_RDONLY);
  if(fd<0)unmodified();
  if(input){fin=tmpfile();if(!fin)return 117;}
  char buf[65536];ssize_t m;
  while((m=read(fd,buf,sizeof buf))>0){
    SHA256_Update(&s,buf,m);if(input&&fwrite(buf,1,m,fin)!=(size_t)m)return 116;
  }
  if(m<0)return 116;
  if(input){rewind(fin);if(dup2(fileno(fin),0)<0)return 116;}
  else close(fd);
 }
 unsigned char hash[32];SHA256_Final(hash,&s);
 string path=string(getenv("LOCAL_MEMO_DIR"))+"/"+(isgit?"git-":material?"ast-":"page-");
 for(auto byte:hash){char m[4];snprintf(m,4,"%02x",byte);path+=m;}
 int hit=open(path.c_str(),O_RDONLY);
 if(hit>=0){copy_fd(hit,1);close(hit);return 0;}
 string tmp=path+".tmp"+to_string(getpid());int out=open(tmp.c_str(),O_CREAT|O_EXCL|O_RDWR,0600);
 FILE* err=tmpfile();
 if(!err||out<0)unmodified();
 pid_t pid=fork();
 if(!pid){if(dup2(out,1)<0||dup2(fileno(err),2)<0)_exit(118);unmodified();}
 int status=0;if(pid<0||waitpid(pid,&status,0)<0)return 115;
 bool warn=lseek(fileno(err),0,SEEK_END)!=0;
 if(warn){lseek(fileno(err),0,SEEK_SET);copy_fd(fileno(err),2);}
 lseek(out,0,SEEK_SET);copy_fd(out,1);close(out);
 if(!warn&&WIFEXITED(status)&&WEXITSTATUS(status)==0)rename(tmp.c_str(),path.c_str());else unlink(tmp.c_str());
 return WIFEXITED(status)?WEXITSTATUS(status):128+WTERMSIG(status);
}
