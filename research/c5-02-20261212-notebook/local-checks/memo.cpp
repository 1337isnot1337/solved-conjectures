// C5-02, 2026-12-12. Memoize only successful, silent, deterministic Pandoc
// data conversions. Use this only in immutable local checkouts of the catalogue.
// Directory keyed by the real Pandoc binary SHA256, reserved for this wrapper.
// c++ -std=c++17 -O2 -Wall -Wextra memo.cpp -lcrypto -o bin/pandoc
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <openssl/sha.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <fcntl.h>
#include <unistd.h>

using std::string;
const char *real;
void must(bool ok) { if (!ok) { perror("memo-pandoc"); std::exit(125); } }
string read_all(int fd) {
    char chunk[16384];
    string s;
    for (;;) {
        ssize_t r = read(fd,chunk,sizeof chunk);
        must(r>=0);
        if (!r) return s;
        s.append(chunk,r);
    }
}
void send_all(int fd, const string& s) {
    for (size_t p=0; p<s.size();) {
        ssize_t n=write(fd,s.data()+p,s.size()-p);
        must(n>0);
        p+=n;
    }
}
string hash(const string& s) {
    unsigned char digest[32];
    SHA256(reinterpret_cast<const unsigned char*>(s.data()),s.size(),digest);
    char hex[65];
    for (int i=0;i<32;++i) std::snprintf(hex+2*i,3,"%02x",digest[i]);
    return hex;
}
string atstart(int fd) {
    must(lseek(fd,0,SEEK_SET)==0);
    return read_all(fd);
}
[[noreturn]] void run(char **args) {
    execv(real,args);
    perror("execv pandoc");
    _exit(127);
}
int main(int argc,char **args) {
    real=getenv("C5_PANDOC_REAL");
    const char *dir=getenv("C5_PANDOC_DIR");
    must(real && *real=='/' && dir && *dir=='/');
    auto is=[&](int i,const char *s){return i<argc && !strcmp(args[i],s);};
    bool md=argc==6 && is(1,"--from") && is(2,"markdown+gfm_auto_identifiers+autolink_bare_uris+tex_math_single_backslash+tex_math_dollars+task_lists-smart") && is(3,"--to") && is(4,"json") && *args[5]=='/';
    bool html=argc==7 && is(1,"--from") && is(2,"json") && is(3,"--to") && is(4,"html5") && is(5,"--mathml") && is(6,"--wrap=none");
    if (!md && !html) run(args);
    string req="v1";
    for (int i=0;i<argc;++i) { req+='\0'; req+=args[i]; }
    for (const char *name: {"LANG","LC_ALL","LC_CTYPE","TZ","HOME","PANDOC_DATA_DIR","SOURCE_DATE_EPOCH"}) {
        req+='\0';
        if (auto v=getenv(name)) { req+=name; req+='='; req+=v; }
    }
    int input=md ? open(args[5],O_RDONLY|O_CLOEXEC):0;
    if(input<0) run(args);
    string data=read_all(input);
    if(md) close(input);
    string key=hash(req+'\0'+data);
    string path=string(dir)+"/"+key;
    int hit=open(path.c_str(),O_RDONLY|O_CLOEXEC|O_NOFOLLOW);
    if(hit>=0) {
        string entry=read_all(hit);
        close(hit);
        if(entry.size()>64 && entry.substr(0,64)==hash(key+entry.substr(64))) {
            send_all(1,entry.substr(64));
            return 0;
        }
    }
    int out=memfd_create("pandoc-out",MFD_CLOEXEC),err=memfd_create("pandoc-err",MFD_CLOEXEC);
    must(out>=0 && err>=0);
    if (html) {
        input=memfd_create("pandoc-in",MFD_CLOEXEC);
        must(input>=0);
        send_all(input,data);
        must(lseek(input,0,SEEK_SET)==0);
    }
    pid_t pid=fork();
    must(pid>=0);
    if(!pid) {
        if(html) must(dup2(input,0)>=0);
        must(dup2(out,1)>=0 && dup2(err,2)>=0);
        run(args);
    }
    int status;
    must(waitpid(pid,&status,0)==pid);
    string output=atstart(out),diagnostic=atstart(err);
    send_all(2,diagnostic);
    if (!WIFEXITED(status)) return 128+WTERMSIG(status);
    int code=WEXITSTATUS(status);
    if(code==0 && diagnostic.empty() && !output.empty()) {
        string tmp=path+".XXXXXX";
        int fd=mkstemp(tmp.data());
        if(fd>=0) {
            send_all(fd,hash(key+output));
            send_all(fd,output);
            must(close(fd)==0);
            must(rename(tmp.c_str(),path.c_str())==0);
        }
    }
    send_all(1,output);
    return code;
}
