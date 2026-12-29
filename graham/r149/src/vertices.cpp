// Independent list for Q4. Test all four-subsets by equality of opposite
// vertex sums. Generate profiles by binary branching in a fixed bit order.
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using M=uint64_t;
int main(){
 vector<array<int,3>> axes={{1,0,0},{0,1,0},{0,0,1},{1,1,0},{1,-1,0},{1,0,1},{1,0,-1},{0,1,1},{0,1,-1},{1,1,1},{1,-1,1},{1,1,-1},{1,-1,-1}};
 auto index=[&](int a,int b){
   assert(a<b);array<int,3> diff{};
   for(int j=0;j<3;j++)diff[j]=((b>>j)&1)-((a>>j)&1);
   if((a^b)&8)return 26+diff[0]+3*diff[1]+9*diff[2];
   for(int i=0;i<13;i++){
    bool same=true,op=true;
    for(int j=0;j<3;j++){same&=axes[i][j]==diff[j];op&=axes[i][j]==-diff[j];}
    if(same||op)return i;
   }
   abort();
 };
 auto eq=[](int a,int b,int c,int d){return (a&b)==(c&d)&&(a|b)==(c|d);};
 set<M> rules;int count=0;
 for(int a=0;a<16;a++)for(int b=a+1;b<16;b++)for(int c=b+1;c<16;c++)for(int d=c+1;d<16;d++){
  if(!eq(a,b,c,d)&&!eq(a,c,b,d)&&!eq(a,d,b,c))continue;
  count++;
  M mask=0;
  for(int x:{a,b,c,d})for(int y:{a,b,c,d})if(x<y)mask|=M(1)<<index(x,y);
  rules.insert(mask);
 }
 cerr<<"Q4 rectangles "<<count<<", constraints "<<rules.size()<<endl;
 vector<pair<unsigned,unsigned>> lists[1024];
 unsigned long long num=0;int nonempty=0;
 for(int k=0;k<1024;k++){
  M g=1+8*k;
  // Clauses not already satisfied are tested at their last assigned coordinate.
  vector<unsigned> last[28][2];
  bool possible=true;
  for(M mask:rules)for(int i:{0,1}){
   M low=mask&8191;
   if(((i?~g:g)&low)!=0)continue;
   unsigned w=mask>>13;
   if(!w){possible=false;break;}
   last[32-__builtin_clz(w)][i].push_back(w);
  }
  vector<uint32_t> got;
  auto branch=[&](auto &&self,int j,unsigned x)->void{
   for(unsigned m:last[j][0])if(!(m&x))return;
   for(unsigned m:last[j][1])if(!(m&~x))return;
   if(j==27){got.push_back(x);return;}
   self(self,j+1,x);
   self(self,j+1,x|(1u<<j));
  };
  if(possible)branch(branch,0,0);
  ifstream in("profiles_"+to_string(k)+".bin",ios::binary);
  vector<uint32_t> want;uint32_t x;
  while(in.read((char*)&x,4))want.push_back(x);
  sort(want.begin(),want.end());sort(got.begin(),got.end());assert(got==want);
  num+=got.size();nonempty+=!got.empty();
 }
 cout<<"Exact equality for 1024 lists, "<<nonempty<<" nonempty, "<<num<<" profiles."<<endl;
}
