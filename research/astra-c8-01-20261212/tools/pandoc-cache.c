/* Optional memoization of the two deterministic Pandoc conversions in build_site.py.
   Unknown argument vectors pass through. Stderr and failure status are preserved.
   Use only for immutable input sources in a single trusted user's build worktrees. */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <openssl/sha.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

#define READER "markdown+gfm_auto_identifiers+autolink_bare_uris+tex_math_single_backslash+tex_math_dollars+task_lists-smart"
static void fail(const char *s) { perror(s); exit(125); }
static void write_all(int fd, const void *p, size_t n) {
    while(n) {
        ssize_t w=write(fd,p,n);
        if (w<0 && errno==EINTR) continue;
        if(w<=0) fail("write");
        p=(const char *)p+w; n-=w;
    }
}
static void copy_file(int from, int to, SHA256_CTX *digest) {
    char buf[65536];
    for (;;) {
        ssize_t n=read(from,buf,sizeof buf);
        if(n<0 && errno==EINTR) continue;
        if(n<0) fail("read");
        if(!n) break;
        if(digest) SHA256_Update(digest,buf,n);
        if(to>=0) write_all(to,buf,n);
    }
}
static int memory(void) {
    int f=memfd_create("sc-pandoc",MFD_CLOEXEC);
    if(f<0) fail("memfd");
    return f;
}
static void seek_to(int fd, off_t offset) {
    if (lseek(fd, offset, SEEK_SET)<0) fail("seek");
}
static const char *get(const char *name) {
    const char *value=getenv(name);
    return value ? value : "";
}
static void add(SHA256_CTX *ctx, const char *str) {
    SHA256_Update(ctx,str,strlen(str)+1);
}
static void trace(const char *kind, const char *key) {
    const char *log=get("SC_PANDOC_TRACE");
    if(!*log) return;
    int fd=open(log,O_WRONLY|O_APPEND|O_CREAT|O_NOFOLLOW,0600);
    if(fd>=0) { dprintf(fd,"%s %s\n",kind,key); close(fd); }
}
static void direct(char **argv) {
    execv(argv[0],argv); fail("exec pandoc");
}
int main(int argc, char **argv) {
    const char *real=get("SC_PANDOC_REAL"), *root=get("SC_PANDOC_CACHE");
    if(!*real) { fputs("Set SC_PANDOC_REAL via enable.sh\n",stderr); return 125; }
    argv[0]=(char *)real;
    int md=(argc==6 && !strcmp(argv[1],"--from") && !strcmp(argv[2],READER)
            && !strcmp(argv[3],"--to") && !strcmp(argv[4],"json") && *argv[5]=='/');
    int html=(argc==7 && !strcmp(argv[1],"--from") && !strcmp(argv[2],"json")
              && !strcmp(argv[3],"--to") && !strcmp(argv[4],"html5")
              && !strcmp(argv[5],"--mathml") && !strcmp(argv[6],"--wrap=none"));
    if(!(md || html) || !*root || strlen(root)>3000 || !*get("SC_PANDOC_SHA")) direct(argv);
    struct stat st;
    if(stat(real,&st)) direct(argv);
    char stamp[300];
    snprintf(stamp,sizeof stamp,"%ju:%ju:%jd:%jd:%jd:%jd:%jd",
            (uintmax_t)st.st_dev,(uintmax_t)st.st_ino,(intmax_t)st.st_size,
            (intmax_t)st.st_mtim.tv_sec,(intmax_t)st.st_mtim.tv_nsec,
            (intmax_t)st.st_ctim.tv_sec,(intmax_t)st.st_ctim.tv_nsec);
    if(strcmp(stamp,get("SC_PANDOC_STAMP"))) direct(argv);
    int input=md ? open(argv[5],O_RDONLY|O_CLOEXEC) : 0;
    if(input<0) direct(argv);
    int tmp=md ? -1 : memory();
    SHA256_CTX ctx;
    SHA256_Init(&ctx);
    add(&ctx,"sc-reader-writer-v1");
    add(&ctx,get("SC_PANDOC_SHA"));
    const char *envs[]={"LANG","LC_ALL","LC_CTYPE","TZ","HOME","XDG_DATA_HOME","PANDOC_DATA_DIR",NULL};
    for(int i=0;envs[i];++i) add(&ctx,get(envs[i]));
    for(int i=1;i<argc-md;++i) add(&ctx,argv[i]);
    /* Explicit format, no sourcepos or includes. Retain the repo-relative path,
       ignoring only the interchangeable checkout prefix. */
    if(md) {
        char cwd[4096];
        if(!getcwd(cwd,sizeof cwd)) direct(argv);
        size_t n=strlen(cwd);
        if(strncmp(argv[5],cwd,n) || argv[5][n]!='/') direct(argv);
        add(&ctx,argv[5]+n+1);
    }
    copy_file(input,tmp,&ctx);
    if(md) close(input); else seek_to(tmp,0);
    unsigned char sum[32],prior[32];
    char key[65],path[4096],lock[4096],temp[4096];
    SHA256_Final(sum,&ctx);
    for(int i=0;i<32;++i) snprintf(key+2*i,3,"%02x",sum[i]);
    snprintf(path,sizeof path,"%s/%s",root,key);
    snprintf(lock,sizeof lock,"%s/%.3s.lock",root,key);
    int lk=open(lock,O_CREAT|O_RDWR|O_CLOEXEC|O_NOFOLLOW,0600);
    if(lk>=0 && flock(lk,LOCK_EX)) fail("cache lock");
    int hit=open(path,O_RDONLY|O_CLOEXEC|O_NOFOLLOW);
    if(hit>=0) {
        SHA256_Init(&ctx); add(&ctx,key);
        if(read(hit,prior,32)==32) {
            copy_file(hit,-1,&ctx);
            SHA256_Final(sum,&ctx);
            if(memcmp(sum,prior,32)==0) {
                trace("hit",key);
                seek_to(hit,32);
                copy_file(hit,1,NULL);
                return 0;
            }
        }
        close(hit);
        trace("damaged",key);
    }
    int out=memory(),err=memory();
    pid_t pid=fork();
    if(pid<0) fail("fork");
    if(!pid) {
        if((!md && dup2(tmp,0)<0)||dup2(out,1)<0||dup2(err,2)<0) fail("dup");
        direct(argv);
    }
    int status;
    while(waitpid(pid,&status,0)<0) if(errno!=EINTR) fail("wait");
    int rc=WIFEXITED(status) ? WEXITSTATUS(status) : 128+WTERMSIG(status);
    if(!rc && lseek(err,0,SEEK_END)==0 && lseek(out,0,SEEK_END)>0) {
        trace("miss",key);
        snprintf(temp,sizeof temp,"%s/.tmp.XXXXXX",root);
        int fd=mkstemp(temp);
        if(fd>=0) {
            SHA256_Init(&ctx); add(&ctx,key);
            seek_to(out,0); copy_file(out,-1,&ctx);
            SHA256_Final(sum,&ctx);
            write_all(fd,sum,32);
            seek_to(out,0); copy_file(out,fd,NULL);
            if(close(fd) || rename(temp,path)) unlink(temp);
        }
    } else trace("uncached",key);
    seek_to(err,0); copy_file(err,2,NULL);
    seek_to(out,0); copy_file(out,1,NULL);
    return rc;
}
