#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <string>
#include <cstring>
#include <algorithm>
#include <sys/mman.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <unistd.h>
#include <cassert>

static long parse(const char*& p) {
 while (*p==' ' || *p=='\t') ++p;
 bool neg=*p=='-'; if(neg) ++p;
 if (*p<'0'||*p>'9') {fprintf(stderr,"bad number %.30s\n",p); exit(1);}
 long n=0; while(*p>='0'&&*p<='9') n=10*n+(*p++-'0');
 return neg?-n:n;
}
int main(int argc,char**argv) {
 if(argc!=4){fprintf(stderr,"input.lrat initial_count output.lrat\n");return 1;}
 int fd=open(argv[1],O_RDONLY); struct stat st; fstat(fd,&st);
 auto data=(const char*)mmap(nullptr,st.st_size,PROT_READ,MAP_PRIVATE,fd,0);
 const char* end=data+st.st_size;
 std::vector<size_t> off(1,0); long final=0; size_t additions=0, dels=0, rat=0;
 for(const char *p=data;p<end;) {
  const char* start=p; long id=parse(p); while(*p==' ')++p;
  if(*p=='d') ++dels;
  else {
   if((size_t)id>=off.size()) off.resize(id+1,0);
   off[id]=start-data+1; ++additions;
   const char* q=p; long v=parse(q); if(v==0) final=id;
   while(v!=0) v=parse(q);
   while((v=parse(q))!=0) if(v<0) ++rat;
  }
  p=(const char*)memchr(p,'\n',end-p); if(!p) break; ++p;
 }
 fprintf(stderr,"add=%zu del=%zu rat=%zu final=%ld max=%zu\n",additions,dels,rat,final,off.size()-1);
 if(!final||rat)return 2;
 std::vector<unsigned char> need(off.size(),0); need[final]=1;
 size_t keep=0;
 for(long id=final;id>0;--id) if(need[id]&&off[id]) {
  ++keep; const char* p=data+off[id]-1; assert(parse(p)==id);
  long v; while((v=parse(p))!=0){}
  while((v=parse(p))!=0) {assert(v>0 && v<id);need[v]=1;}
 }
 fprintf(stderr,"needed additions=%zu\n",keep);
 long initial=atol(argv[2]); std::vector<long> renum(off.size(),0);
 for(long i=1;i<=initial;++i) renum[i]=i;
 long next=initial;
 FILE* out=fopen(argv[3],"w");
 for(long id=initial+1;id<=final;++id) if(need[id]&&off[id]) {
  renum[id]=++next;
  const char* p=data+off[id]-1; parse(p);
  fprintf(out,"%ld ",next);
  long v; while((v=parse(p))!=0) fprintf(out,"%ld ",v);
  fprintf(out,"0 ");
  while((v=parse(p))!=0) {assert(renum[v]);fprintf(out,"%ld ",renum[v]);}
  fprintf(out,"0\n");
 }
 fclose(out); fprintf(stderr,"last=%ld\n",next);
}
