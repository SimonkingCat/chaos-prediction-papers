// Exact R92 exclusion, C++17. All arithmetic in the linear filter is
// modulo 2^64. A collision retains extra candidates and cannot erase a hit.
// Example, independent of thread count:
// g++ -O3 -march=native -std=c++17 -fopenmp Twelve92.cpp -o twelve
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <map>
#include <set>
#include <fstream>
#include <string>
#include <vector>
#ifdef __AVX512F__
#include <immintrin.h>
#endif
#ifdef _OPENMP
#include <omp.h>
#endif
using namespace std;
using U=uint64_t;
using Mask=array<U,8>;
Mask operator&(Mask a,const Mask& b){for(int i=0;i<8;i++)a[i]&=b[i];return a;}
Mask operator^(Mask a,const Mask& b){for(int i=0;i<8;i++)a[i]^=b[i];return a;}
Mask mux(Mask a,Mask b,Mask z){return a^((a^b)&z);}
Mask one,chi[512];
int wt(int k){return __builtin_popcount(k);}
#ifdef R92_CROSS
const int G=397,H=120,S=54,T=99;
#else
const int G=99,H=397,S=316,T=406;
#endif
int req[]={29,339,218,47,135,316,54,397,406,99,120,464};
struct Node{int r,x,y;};
struct Fam{
 vector<Mask> tt;
 vector<Node> nodes;
 vector<int> good, canonical,opp;
 vector<vector<int>> stab;
 vector<vector<int>> mov;

};
int neg(int val){return val>>9;}
int var(int val){return val&511;}
Mask atom(int i){return neg(i)?one^chi[var(i)]:chi[var(i)];}
Mask shift(Mask a,int s){
 for(int j=1;j<512;j*=2) if(s&j){
  if(j>=64){int k=j/64;for(int i=0;i<8;i++)if(!(i&k))swap(a[i],a[i+k]);}
  else for(int i=0;i<8;i++){
    U m=chi[j][0];a[i]=((a[i]&m)>>j)|((a[i]&~m)<<j);
  }
 }
 return a;
}
Fam fs[9];
void init(int skip){
 auto &f=fs[skip];int m=1<<skip;
 map<Mask,int> ids;
 for(int r=1;r<512;r*=2)if(r!=m){
  vector<int> poss{0,512};
  for(int i=1;i<512;i*=2)if(i!=m&&i!=r)poss.push_back(i),poss.push_back(i+512);
  for(int x:poss)for(int y:poss){
   Mask z=mux(atom(x),atom(y),chi[r]);
   if(ids.emplace(z,f.tt.size()).second) f.nodes.push_back({r,x,y}),f.tt.push_back(z);
  }
 }
 int sz=f.tt.size();for(auto x:f.tt)f.opp.push_back(ids.at(x^one));
 f.mov.resize(sz);f.stab.resize(sz);f.canonical.resize(sz);
 for(int k=0;k<sz;k++){
  f.mov[k].resize(512);int low=k;
  for(int a=0;a<512;a++)if(!(a&m)){
   Mask t=shift(f.tt[k],a);
   if(wt(a&G)%2)t=t^one;
   int j=ids.at(t);
   f.mov[k][a]=j;
   low=min(low,j);
   if(k==j)f.stab[k].push_back(a);
  }
  f.canonical[k]=low;
  if(k==low)f.good.push_back(k);
 }
}
template<typename T>void walsh(T* a){for(int j=1;j<512;j*=2)for(int i=0;i<512;i+=j*2)for(int t=i;t<i+j;t++){T x=a[t],y=a[t+j];a[t]=x+y;a[t+j]=x-y;}}
bool forced[512];
vector<int> forb;
void setup(){
 one.fill(~U(0));
 for(int s=0;s<512;s++)for(int i=0;i<512;i++)if(wt(i&s)%2)chi[s][i/64]|=U(1)<<(i%64);

 for(int i=1;i<512;i++){
  bool ok=true;
  for(int x:req)for(int y:req)if(wt(x^y)>=7&&wt(x^i)>=4&&wt(y^i)>=4&&wt(x^y^i)>=7)ok=false;
  if(!ok)forced[i]=true,forb.push_back(i);
 }
 for(int i=0;i<9;i++)init(i);
}
std::set<Mask> core;
struct Stat{
 U g=0,h=0,p=0;
 U chk[12]{};
 U tried=0;
 void show(int j){
  cout<<j<<" "<<g<<" "<<tried<<" "<<h<<" "<<p;
  for(int i=0;i<10;i++)cout<<" "<<chk[i];
  cout<<endl;
 }
 void add(const Stat& r){
  g+=r.g; tried+=r.tried; h+=r.h; p+=r.p;
  for(int i=0;i<10;i++)chk[i]+=r.chk[i];
 }
};
#ifdef R92_CROSS
int order[]={406,99,54,316,135,47,464,339,218,29};
#else
int order[]={54,316,406,120,135,47,464,339,218,29};
#endif

// A depth-one decoder on domain D exists iff goal is constant or a signed
// coordinate there. Empty domains are allowed. The optional vector version
// implements exactly the two emptiness checks in the scalar version.
inline bool leaf(const Mask& D,const Mask& goal){
#ifdef __AVX512F__
 const auto d=_mm512_loadu_si512(D.data());
 const auto t=_mm512_loadu_si512(goal.data());
 auto good=[&](int i){
  auto z=_mm512_xor_si512(t,_mm512_loadu_si512(chi[i].data()));
  return !_mm512_test_epi64_mask(d,z)||!_mm512_test_epi64_mask(d,_mm512_xor_si512(z,_mm512_set1_epi64(-1)));
 };
 return good(0)||good(1)||good(2)||good(4)||good(8)||good(16)||
        good(32)||good(64)||good(128)||good(256);
#else
 for(int i:{0,1,2,4,8,16,32,64,128,256}){
  U same=0,diff=0;
  for(int j=0;j<8 && (!same||!diff);j++){
   U z=goal[j]^chi[i][j];
   same|=D[j]&~z;
   diff|=D[j]&z;
  }
  if(!same||!diff)return true;
 }
 return false;
#endif
}
inline bool branch(const Mask& D,const Mask& goal,int skip){
 for(int j=1;j<512;j*=2)if(!(j&skip)){
  Mask sub=D&chi[j];
  if(leaf(sub,goal)&&leaf(D^sub,goal))return true;
 }
 return false;
}
bool target(const Mask& domain,const Mask& goal,int skip=0){
 for(int i=1;i<512;i*=2)if(!(i&skip)){
  Mask sub=domain&chi[i];
  if(branch(sub,goal,skip|i)&&branch(domain^sub,goal,skip|i))return true;
 }
 return false;
}
void visit(Stat &s,const Mask& A){
 s.p++;
 int d=0;
 for(int t:order){
  if(!target(A,chi[t]))return;
  s.chk[d++]++;
  if(d==7){
#ifdef _OPENMP
   #pragma omp critical
#endif
   core.insert(A);
  }
 }
 cerr<<"Surviving group:";
 for(U x:A)cerr<<" "<<x;
 cerr<<endl;
 abort();
}
constexpr int SIZE=4096;
struct Counter{
 Stat s;
 int heads[SIZE],link[3000];U keys[3000];
 void run(Mask g){
  s.g++;
  int b[512];vector<int> spec;
  for(int i=0;i<512;i++)b[i]=int(g[i/64]>>(i%64)&1);
  walsh(b); for(int i=0;i<512;i++)if(b[i])spec.push_back(i);
  // At forced frequencies W(A)=0. At omitted frequencies the correction
  // 2 W(A)-W(g) is zero because two other partners must work on g.
  U coeff[512],p[512],a=0;
  U seed=(G==99?1:58291);
  for(int i=0;i<512;i++){
    bool omit=false;
    for(int t:{S,T}){
      bool ok=false;for(int k:spec)if(wt(i^k^t)<=3){ok=true;break;}
      if(!ok){omit=true;break;}
    }
    if(omit&&forced[i]&&b[i])return;
    seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;
    coeff[i]=(omit||forced[i])?seed:0;
    if(forced[i])a+=seed*b[i];
  }
  s.tried++;
  walsh(coeff);
  for(int i=0;i<512;i++){
   U z=U(0)-(g[i>>6]>>(i&63)&1);
   p[i]=z&((wt(i&H)%2)?-coeff[i]:coeff[i]);
  }
  walsh(p);
  for(int j=0;j<9;j++){
   auto &f=fs[j]; int n=f.nodes.size(),r=1<<j;
   signed char ok[2][3000];memset(ok,-1,sizeof(ok));
   auto can=[&](int k,int b){
    if(ok[b][k]>=0)return ok[b][k]!=0;
    Mask domain=g&chi[r]; if(!b)domain=g^domain;
    bool pass=true;
    for(int t:{S,T})
     if(!target(domain,chi[t^H]^f.tt[k],r)){pass=false;break;}
    ok[b][k]=pass;return pass;
   };
   memset(heads,0xff,sizeof(heads));
   U two[2][1024];
   for(int i=0;i<512;i++){
    U x=p[i],y=p[i^r];
    two[0][i]=x+y;two[1][i]=x-y;
    two[0][i+512]=-two[0][i];two[1][i+512]=-two[1][i];
   }
   // Four times the signed contribution of a child of the root:
   // two selector bits, then one signed coordinate (or a constant).
   auto get=[&](int k,int b){
    auto [u,x,y]=f.nodes[k];auto q=two[b];
    return q[x]+q[x^u]+q[y]-q[y^u];
   };
   for(int k=0;k<n;k++){
    U v=get(k,0);int l=v>>(64-12);
    keys[k]=v;link[k]=heads[l];heads[l]=k;
   }
   for(int k=0;k<n;k++){
    U v=-4*a-get(k,1);int l=v>>(64-12);
    for(int z=heads[l];z>=0;z=link[z])if(keys[z]==v){
     s.h++;
     if(!can(k,1))break;
     if(!can(z,0))continue;
     visit(s,g&(one^chi[H]^mux(f.tt[z],f.tt[k],chi[r])));
    }
   }
  }
 }
};
// Input translations preserve all requests (toggle the leaf answers).
// The least first child in its orbit is necessary. Moving the root bit
// across the cut swaps children and may complement their truth tables.
struct Task{int j,x;};
int main(int argc,char**argv){
 setup();
 // A linear group has an independent distance-to-span test for all requests.
 for(auto pair: {array<int,2>{99,396},array<int,2>{31,196},array<int,2>{7,408}}){
  int a=pair[0],b=pair[1];
  Mask group=one^(chi[a]^chi[b]^(chi[a]&chi[b]));
  for(int t=0;t<512;t++){
   bool allowed=min({wt(t),wt(t^a),wt(t^b),wt(t^a^b)})<=3;
   if(target(group,chi[t])!=allowed)return 4;
  }
 }
 int only=argc==2?atoi(argv[1]):-1;
 if(forb.size()!=134||only < -1||only>8||argc>2)return 2;
 vector<Task> tasks;
 Stat root[9]{},total{};
 for(int j=0;j<9;j++)if(only<0||only==j){
  if(fs[j].tt.size()!=1642)return 3;
  for(int x:fs[j].good)tasks.push_back({j,x});
 }
 cout<<"root canonical searched joins groups";
 for(int t:order)cout<<" "<<t;
 cout<<endl;
#ifdef _OPENMP
 #pragma omp parallel for schedule(dynamic,1)
#endif
 for(int q=0;q<(int)tasks.size();q++){
  Counter c{};
  auto [j,x]=tasks[q];
  auto &f=fs[j];int r=1<<j;
  for(int y=0;y<(int)f.tt.size();y++){
   if(f.canonical[(r&G)?f.opp[y]:y]<x)continue;
   bool good=true;
   for(int a:f.stab[x])if(f.mov[y][a]<y){good=false;break;}
   if(!good)continue;
   c.run(one^chi[G]^mux(f.tt[x],f.tt[y],chi[r]));
  }
#ifdef _OPENMP
  #pragma omp critical
#endif
  root[j].add(c.s);
 }
 for(int j=0;j<9;j++)if(only<0||only==j){
  root[j].show(j); total.add(root[j]);
 }
 if(only<0){
  if(const char *path=std::getenv("R92_EXPORT")){
   std::ofstream out(path);
   for(auto row:core){
    for(auto x:row)out<<x<<" ";
    out<<"\n";
   }
   if(!out)return 5;
  }
  cout<<"core distinct masks before translating "<<core.size()<<endl;
  total.show(-1);
  cout<<"PASS no group for the twelve requests"<<endl;
 }
}
