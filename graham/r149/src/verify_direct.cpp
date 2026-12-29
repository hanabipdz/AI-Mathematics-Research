#include <algorithm>
#include <array>
#include <charconv>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using C=std::vector<int>;
constexpr int N=1092;
int idx(int x){if(!x||std::abs(x)>N)throw std::runtime_error("literal");return 2*std::abs(x)+(x<0);}
C norm(C c){std::sort(c.begin(),c.end());c.erase(std::unique(c.begin(),c.end()),c.end());return c;}
C parse(const std::string& s,int start=0){
 C c;const char* p=s.data()+start;const char* end=s.data()+s.size();
 while(p<end){while(p<end&&*p==' ')++p;if(p==end)break;int x;
 auto z=std::from_chars(p,end,x);if(z.ec!=std::errc())throw std::runtime_error("parse");p=z.ptr;
 if(!x)return c;idx(x);c.push_back(x);}
 throw std::runtime_error("terminator");
}
class Check{
 std::vector<C> cs;
 std::array<std::vector<int>,2*N+2> watch;
 std::array<signed char,N+1> val{};
 std::vector<int> trail;
 size_t head=0,root=0;
 bool inconsistent=false;
 int value(int x)const{return x>0?val[x]:-val[-x];}
 bool assign(int x){int v=value(x);if(v)return v>0;val[std::abs(x)]=x>0?1:-1;trail.push_back(x);return true;}
 bool propagate(){
  while(head<trail.size()){
   int bad=-trail[head++];auto& w=watch[idx(bad)];size_t i=0;
   while(i<w.size()){
    int id=w[i];auto& c=cs[id];
    if(c[0]==bad)std::swap(c[0],c[1]);
    if(c[1]!=bad)throw std::runtime_error("watch");
    if(value(c[0])>0){++i;continue;}
    size_t k=2;while(k<c.size()&&value(c[k])<0)++k;
    if(k<c.size()){std::swap(c[1],c[k]);watch[idx(c[1])].push_back(id);w[i]=w.back();w.pop_back();}
    else {if(!assign(c[0]))return false;++i;}
   }
  }return true;
 }
 void reset(size_t mark){while(trail.size()>mark){val[std::abs(trail.back())]=0;trail.pop_back();}head=mark;}
public:
 bool rup(const C& c){
  if(inconsistent)return true;
  bool ok=true;
  for(int x:c)if(!assign(-x)){ok=false;break;}
  if(ok)ok=propagate();
  reset(root);
  return !ok;
 }
 void insert(C c){
  if(inconsistent)return;
  c=norm(c);int id=cs.size();cs.push_back(c);auto& v=cs.back();
  if(v.empty()){inconsistent=true;return;}
  int a=-1,b=-1;
  for(int i=0;i<(int)v.size();++i)if(value(v[i])>=0){if(a<0)a=i;else{b=i;break;}}
  if(a<0){inconsistent=true;return;}
  if(a!=0)std::swap(v[0],v[a]);
  if(v.size()>1){
   if(b==0)b=a;
   if(b>0&&b!=1)std::swap(v[1],v[b]);
   watch[idx(v[0])].push_back(id);watch[idx(v[1])].push_back(id);
  }
  if(b<0&&value(v[0])==0){if(!assign(v[0])||!propagate()){inconsistent=true;return;}}
  root=trail.size();head=root;
 }
};
int main(int argc,char**argv){
 if(argc!=3)return 2;
 std::ifstream cn(argv[1]),pf(argv[2]);if(!cn||!pf)return 2;
 Check ck;std::vector<C> orig;std::string l;
 while(std::getline(cn,l)){if(l.empty()||l[0]=='p'||l[0]=='c')continue;C c=parse(l);orig.push_back(norm(c));ck.insert(c);}
 size_t n=0,steps=0;
 while(std::getline(pf,l)){
  if(l.empty()||l[0]=='c')continue;
  if(l[0]=='i'){if(n>=orig.size()||orig[n++]!=norm(parse(l,2)))return 3;continue;}
  C c=parse(l);
  if(!ck.rup(c)){std::cerr<<"bad RUP "<<steps<<"\n";return 4;}
  ++steps;if(c.empty()){std::cout<<"VERIFIED "<<steps<<" RUP\n";return 0;}
  ck.insert(c);
 }
 return 6;
}
