#include <array>
#include <algorithm>
#include <vector>
#include <set>
#include <map>
#include <iostream>
#include <fstream>
#include <cassert>
#include <bit>
using V=std::array<int,4>;
int norm(V v){for(int a:v)if(a){if(a<0)for(int&b:v)b=-b;break;}int x=0;for(int i=0;i<4;i++)x+=((v[i]+1)<<(2*i));return x;}
V neg(V v){for(int&x:v)x=-x;return v;}
int main(){
 std::vector<V> dirs;std::map<int,int> ids;
 // G directions: units then supports 3,5,6,7, with negative masks increasing.
 auto make=[](int s,int m){V v{};for(int i=0;i<3;i++)if(s>>i&1)v[i]=(m>>i&1)?-1:1;return v;};
 for(int i=0;i<3;i++)dirs.push_back(make(1<<i,0));
 for(int s:{3,5,6,7})for(int m=0;m<8;m++)if(!(m&~s)&&!(m&(s&-s)))dirs.push_back(make(s,m));
 assert(dirs.size()==13);
 for(int i=0;i<13;i++)ids[norm(dirs[i])]=i;
 std::vector<std::array<unsigned,2>> xd;
 for(int i=0;i<27;i++){
  int t=i;V v{};for(int j=0;j<3;j++){v[j]=t%3-1;t/=3;}v[3]=1;
  ids[norm(v)]=13+i;xd.push_back({unsigned(i),0});
 }
 std::vector<V> all;
 for(int i=0;i<81;i++){int t=i;V v{};for(int j=0;j<4;j++){v[j]=t%3-1;t/=3;}if(v==V{})continue;if(ids.count(norm(v))&&norm(v)==([&](){int z=0;for(int j=0;j<4;j++)z+=((v[j]+1)<<(2*j));return z;})())all.push_back(v);}
 assert(all.size()==40);
 std::set<std::array<int,4>> rules;
 for(V a:all)for(V b:all){
  bool ok=true;V plus{},minus{};for(int j=0;j<4;j++){if(a[j]&&b[j])ok=false;plus[j]=a[j]+b[j];minus[j]=a[j]-b[j];}
  if(!ok)continue;
  std::array<int,4> q{ids.at(norm(a)),ids.at(norm(b)),ids.at(norm(plus)),ids.at(norm(minus))};std::sort(q.begin(),q.end());rules.insert(q);
 }
 int k; while(std::cin>>k){
  unsigned G=1|(unsigned(k)<<3);
  std::vector<std::pair<unsigned,unsigned>> clauses;
  bool bad=false;
  for(auto q:rules){
   for(int color=0;color<2;color++){
    bool sat=false;unsigned mask=0;
    for(int v:q)if(v<13){if(((G>>v)&1)!=unsigned(color))sat=true;}else mask|=1u<<(v-13);
    if(!sat){if(!mask)bad=true;else clauses.emplace_back(mask,color);}
   }
  }
  if(bad)continue;
  std::sort(clauses.begin(),clauses.end());clauses.erase(std::unique(clauses.begin(),clauses.end()),clauses.end());
  std::vector<unsigned> out;
  auto dfs=[&](auto&&self,unsigned known,unsigned red)->void{
   while(true){
    bool changed=false;
    for(auto [mask,col]:clauses){
     // Clause forbids all variables equal to col.
     unsigned wrong=col?(known&~red&mask):(red&mask);
     if(wrong)continue;
     unsigned free=mask&~known;
     if(!free)return;
     if(!(free&(free-1))){known|=free;if(!col)red|=free;changed=true;}
    }
    if(!changed)break;
   }
   if(known==((1u<<27)-1)){out.push_back(red);return;}
   unsigned best=0;int score=-1;
   for(int i=0;i<27;i++)if(!(known>>i&1)){
    int s=0;for(auto [m,c]:clauses)if((m>>i&1)&&!(c?(known&~red&m):(red&m)))s+=1<<std::max(0,5-std::popcount(m&~known));
    if(s>score){score=s;best=1u<<i;}
   }
   assert(best);self(self,known|best,red);self(self,known|best,red|best);
  };
  dfs(dfs,0,0);
  std::cout<<k<<" "<<out.size()<<"\n";
  if(!out.empty()){
   std::ofstream f("profiles_"+std::to_string(k)+".bin",std::ios::binary);f.write((char*)out.data(),4*out.size());
  }
 }
}
