#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
#include <string>
#include <set>
#include <bitset>
// See Two.md. Boundary entries are remaining triangle counts, not degrees.
using namespace std;
using ll=long long;
using S=string;
int need(const S&b,const S&extra){
 int k=6;
 for(int i:b) k+=i-3;
 for(int i:extra) k+=i-6;
 return k;
}
S can(const S&b){
 int n=b.size();
 S r=b;
 for(int i=0;i<n;i++)if(b[i]<=r[0]){
  for(int s:{1,-1}){
   int k=i;
   for(int j=0;j<n;j++){
    if(b[k]>r[j])break;
    if(b[k]<r[j]){
     for(;j<n;j++,k=(k+s+n)%n)r[j]=b[k];
     break;
    }
    k=(k+s+n)%n;
   }
  }
 }
 return r;
}

// A disk is keyed by residual face counts on the boundary, exceptional
// interior degrees and number of interior degree-six vertices.
struct Node;
struct Step{
 int degree,third;
 Node *left,*right;
 S L,R;
};
struct Node{
 int len;
 vector<Step> steps;
};
unordered_map<S,Node> store;
Node* build(S b,const S&x,int n6,S ids,S& ord){
 int h=b.size(),n5=need(b,x),nint=n6+n5+x.size();
 if(n6<0||n5<0||h<3)return nullptr;
 for(int k:b)if(k<1||k>h+nint-2)return nullptr;
 S a=can(b);
 ord.resize(h);
 for(int j=0;j<h;j++)for(int sign:{1,-1}){
  int i=0;
  for(;i<h;i++)if(a[i]!=b[(h+j+sign*i)%h])break;
  if(i==h){for(i=0;i<h;i++)ord[i]=ids[(h+j+sign*i)%h];goto found;}
 }
 assert(false);
 found:
 S key=a+'\0'+x+char(n6);
 auto [it,fresh]=store.try_emplace(key);
 Node* nd=&it->second;
 if(!fresh)return nd->steps.empty()?nullptr:nd;
 nd->len=h;
 S I;for(int j=0;j<h;j++)I+=char(j);
 if(h==3&&!nint)nd->steps.push_back({0,2,nullptr,nullptr,{},{}});
 else if(a[0]==1){
  if(h==3)return nullptr;
  a[1]--;a.back()--;
  Step m{0,h-1,nullptr,nullptr,{},{}};
  m.left=build(a.substr(1),x,n6,I.substr(1),m.L);
  if(m.left)nd->steps.push_back(m);
 }else{
  a[0]--;a[1]--;
  for(int j=-2;j<(int)x.size();j++){
   if((j==-2&&!n5)||(j==-1&&!n6)||(j>0&&x[j]==x[j-1]))continue;
   int d=j==-2?5:j==-1?6:x[j];S r=x;
   if(j>=0)r.erase(j,1);
   Step m{d,h,nullptr,nullptr,{},{}};
   m.left=build(a.substr(0,1)+char(d-1)+a.substr(1),r,n6-(j==-1),I.substr(0,1)+char(h)+I.substr(1),m.L);
   if(m.left)nd->steps.push_back(m);
  }
  for(int j=3;j<h-1;j++)for(int t=1;t<a[j]-1;t++){
   S L=a.substr(1,j-1)+char(t),R=char(a[j]-1-t)+a.substr(j+1)+a[0];
   for(int w=0;w<(1<<(int)x.size());w++){
    S y,z;
    bool valid=true;
    for(int k=0;k<(int)x.size();k++){
     if(k>0&&x[k]==x[k-1]&&(w>>(k-1)&3)==2)valid=false;
     (w>>k&1?y:z)+=x[k];
    }
    if(!valid||need(L,y)<0||need(R,z)<0)continue;
    for(int v=0;v<=n6;v++){
     Step m{0,j,nullptr,nullptr,{},{}};
     m.left=build(L,y,v,I.substr(1,j),m.L);
     if(!m.left)continue;
     m.right=build(R,z,n6-v,I.substr(j)+I[0],m.R);
     if(m.right)nd->steps.push_back(m);
    }
   }
  }
 }
 return nd->steps.empty()?nullptr:nd;
}
#include <fstream>
#include <functional>
int n,faces,degree[32],color[32],target[32],chosen[32];
int T[64][3],bound[6][6][6],alpha[6];
ll raw,pass;
map<S,ll> rings;
ofstream out;
void check(){
 raw++;
 int sc=-12566370;
 for(int i=0;i<n;i++)sc+=alpha[color[i]];
 for(int j=0;j<faces;j++)sc+=bound[color[T[j][0]]][color[T[j][1]]][color[T[j][2]]];
 if(sc<0)return;
 unsigned nb[32]={};
 for(int j=0;j<faces;j++)for(int k=0;k<3;k++){
  int a=T[j][k],b=T[j][(k+1)%3];
  nb[a]|=1u<<b;nb[b]|=1u<<a;
 }
 for(int i=0;i<n;i++)if(int(bitset<32>(nb[i]).count())!=degree[i])return;
 pass++;

 for(int i=0;i<n;i++)out<<color[i];
 for(int j=0;j<faces;j++)out<<" "<<char(65+T[j][0])<<char(65+T[j][1])<<char(65+T[j][2]);
 out<<"\n";
}
void assign(int i){
 if(i==n){check();return;}
 int d=degree[i];
 if(chosen[d]<target[d]){
  color[i]=clamp(d-4,2,4);chosen[d]++;assign(i+1);chosen[d]--;
 }
 if(!i)return;
 int required=target[d]-chosen[d];
 if(required)for(int j=i+1;j<n&&required;j++)required-=degree[j]==d;
 if(!required){color[i]=(d>=6);assign(i+1);}
}

struct Frame{Node* nd;int ids[32];Frame* after;};
void emit(Frame* f,int i,int z){
 if(!f){assert(z==n&&i==faces);assign(0);return;}
 int h=f->nd->len;
 f->ids[h]=z;
 T[i][0]=f->ids[0];T[i][1]=f->ids[1];
 for(auto &a:f->nd->steps){
  Frame u,v;
  T[i][2]=f->ids[a.third];
  if(a.degree)degree[z]=a.degree;
  Frame* link=f->after;
  if(a.right){
   v.nd=a.right;v.after=link;
   for(int j=0;j<v.nd->len;j++)v.ids[j]=f->ids[(int)a.R[j]];
   link=&v;
  }
  if(a.left){
   u.nd=a.left;u.after=link;
   for(int j=0;j<u.nd->len;j++)u.ids[j]=f->ids[(int)a.L[j]];
   link=&u;
  }
  emit(link,i+1,z+(a.degree>0));
 }
}
void roots(S b,S x,int n5,int n6,int d){
 if(!d){
  if(can(b)!=b)return;
  int h=b.size();
  // Count all labelled ring words in this dihedral orbit, with edge weights.
  set<S> orbit;
  ll weight=1;
  S counts=b;
  sort(counts.begin(),counts.end());
  for(char &k:counts)k+=2+'0';
  for(int i=0;i<h;i++){
   S w=b.substr(i)+b.substr(0,i);
   orbit.insert(w);
   reverse(w.begin(),w.end());
   orbit.insert(w);
   weight*=1+abs(b[i]-b[(i+1)%h]);
  }
  rings[counts]+=weight*orbit.size();
  assert(need(b,x)==n5);
  S ids;
  for(int i=0;i<h;i++){
   ids+=char(i+1);
   degree[i+1]=b[i]+2;
   T[i][0]=0;T[i][1]=i+1;T[i][2]=(i+h-1)%h+1;
  }
  Frame f;f.after=nullptr;
  S q; f.nd=build(b,x,n6,ids,q);
  if(!f.nd)return;
  for(int i=0;i<h;i++)f.ids[i]=q[i];
  emit(&f,h,h+1);
  return;
 }
 if(n5)roots(b+char(3),x,n5-1,n6,d-1);
 if(n6)roots(b+char(4),x,n5,n6-1,d-1);
 for(int i=0;i<(int)x.size();i++)if(!i||x[i]!=x[i-1]){
  S y=x;y.erase(i,1);roots(b+char(x[i]-2),y,n5,n6,d-1);
 }
}
int main(int argc,char**argv){
 for(int i=0;i<5;i++)cin>>alpha[i];
 for(int i=0;i<5;i++)for(int j=0;j<5;j++)for(int k=0;k<5;k++)cin>>bound[i][j][k];
 S a,b;
 assert(argc==2 && cin.good());
 out.open(argv[1]);
 assert(out.good());
 while(cin>>a>>b){
  n=a.size()+b.size();faces=2*n-4;
  fill(target,target+32,0);for(int d:a)target[d-'0']++;
  int root=a[0]-'0';degree[0]=root;
  S x;int n5=0,n6=0;
  for(int i:(a.substr(1)+b)){
   int d=i-'0';
   if(d==5)n5++;else if(d==6)n6++;else x+=char(d);
  }
  sort(x.begin(),x.end());
  assert((a.size()==2 || a.size()==3) && n+int(a.size())==32 && x.size()<=4);
  raw=pass=0;rings.clear();
  roots("",x,n5,n6,root);
  out.flush();
  assert(out.good());
  cout<<a<<" "<<b<<" "<<raw<<" "<<pass;
  for(const auto &entry:rings)cout<<" "<<entry.first<<"="<<entry.second;
  cout<<endl;
  store.clear();
 }
}
