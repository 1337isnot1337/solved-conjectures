/* Homelab memoization of successful Pandoc conversions over unchanged input bytes.
 * Only two pure conversions used in this repository are eligible. All other calls
 * pass through. Failures and warnings always go to the caller and are not cached. */
#include <stdio.h>
#include <stdlib.h>
#include <openssl/sha.h>
#include <unistd.h>
#include <sys/wait.h>
#include <fcntl.h>
#include <string.h>
#include <sys/stat.h>
#define need(cond) do { if (!(cond)) { perror(#cond); exit(110); } } while(0)
static const char *bin="/replace/with/real/pandoc";
static const char *path="/replace/with/read-only/cache";
static void copy(FILE *from,FILE *to,SHA256_CTX *ctx){
    char buf[65536]; size_t n;
    while ((n=fread(buf,1,sizeof buf,from))) {
        if (ctx) SHA256_Update(ctx,buf,n);
        if (to) need(fwrite(buf,1,n,to)==n);
    }
    need(!ferror(from));
    if (to) need(!fflush(to));
}
int main(int argc,char**argv){
    argv[0]=(char*)bin;
    int md=argc==6 && !strcmp(argv[1],"--from") && !strcmp(argv[2],"markdown+gfm_auto_identifiers+autolink_bare_uris+tex_math_single_backslash+tex_math_dollars+task_lists-smart") &&
       !strcmp(argv[3],"--to") && !strcmp(argv[4],"json") && argv[5][0]=='/';
    int html=argc==7 && !strcmp(argv[1],"--from") && !strcmp(argv[2],"json") &&
       !strcmp(argv[3],"--to") && !strcmp(argv[4],"html5") && !strcmp(argv[5],"--mathml") && !strcmp(argv[6],"--wrap=none");
    if (!(md||html)) { execv(bin,argv); perror(bin);return 111;}
    SHA256_CTX ctx;
    SHA256_Init(&ctx);
    struct stat meta;
    need(!stat(bin,&meta));
    SHA256_Update(&ctx,&meta.st_ino,sizeof meta.st_ino);
    SHA256_Update(&ctx,&meta.st_size,sizeof meta.st_size);
    SHA256_Update(&ctx,&meta.st_mtim,sizeof meta.st_mtim);
    /* Same relative path under another checkout. Only our exact Markdown
       reader is eligible. No source positions, file scope, or external input.
       Use the original checkout prefix in the key for v1 compatibility. */
    for (int i=0;i<argc;i++) {
        char cwd[8192],canonical[16384];
        const char *s=argv[i];
        if (md && i==5 && getcwd(cwd,sizeof cwd)) {
            size_t n=strlen(cwd);
            if (!strncmp(s,cwd,n) && s[n]=='/' && strlen(s)<sizeof cwd) {
                snprintf(canonical,sizeof canonical,"/replace/with/key/prefix%s",s+n);
                s=canonical;
            }
        }
        SHA256_Update(&ctx,s,strlen(s)+1);
    }
    FILE *in=html?stdin:fopen(argv[5],"rb"); need(in);
    FILE *feed=html?tmpfile():NULL;
    if (html) need(feed);
    copy(in,feed,&ctx);
    if (md) fclose(in);else rewind(feed);
    unsigned char digest[32];SHA256_Final(digest,&ctx);
    char key[65],dest[512],tmp[512];
    for(int i=0;i<32;i++)sprintf(key+2*i,"%02x",digest[i]);
    snprintf(dest,sizeof dest,"%s/%s",path,key);
    FILE *hit=fopen(dest,"rb");
    if (hit) {copy(hit,stdout,NULL);return 0;}
    const char *own="/replace/with/private/cache";
    snprintf(dest,sizeof dest,"%s/%s",own,key);
    hit=fopen(dest,"rb");
    if(hit) {copy(hit,stdout,NULL);return 0;}
    snprintf(tmp,sizeof tmp,"%s/miss-XXXXXX",own);
    int fd=mkstemp(tmp);need(fd>=0);
    FILE *out=fdopen(fd,"w+b"),*err=tmpfile();need(out && err);
    pid_t pid=fork();need(pid>=0);
    if (!pid){
        if(html)need(dup2(fileno(feed),0)>=0);
        need(dup2(fd,1)>=0 && dup2(fileno(err),2)>=0);
        execv(bin,argv);perror(bin);_exit(111);
    }
    int status;need(waitpid(pid,&status,0)==pid);
    int ok=WIFEXITED(status) && !WEXITSTATUS(status);
    need(!fstat(fileno(err),&meta));
    rewind(err); copy(err,stderr,NULL); rewind(out);copy(out,stdout,NULL);
    if (!ok || meta.st_size || rename(tmp,dest)) unlink(tmp);
    return WIFEXITED(status)?WEXITSTATUS(status):112;
}
