// Upper capacities by gap for the last three ordinary queries, R57.
// Input: none. Output: leaf price followed by total bounds for gaps 0,1,2.
// One successful input is worth 10 units. Compile as C++17 with assertions.
#ifdef NDEBUG
#error "Do not disable assertions"
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

namespace {
using namespace std;
constexpr int n=19, labels=2*n, size=1<<n, threshold=300;
using Heights=array<int8_t,n+1>;
using Caps=int[labels][labels][labels];
Caps caps[3]={};
vector<Heights> heights(size);
vector<int> pool[n+2];
int steps,gap;

// For a given common band count every three-site reply pattern by
// inclusion-exclusion from moments of orders 0 to 3.
void offer(const vector<int>& words){
    int total=int(words.size());
    int cnt[n][n]={},corr[n][n][n]={};
    for(int x:words)for(int p=x;p;p&=p-1){
        int i=__builtin_ctz(p);
        ++cnt[i][i];
        for(int q=p&(p-1);q;q&=q-1){
            int j=__builtin_ctz(q);
            ++cnt[i][j];
            for(int r=q&(q-1);r;r&=r-1)++corr[i][j][__builtin_ctz(r)];
        }
    }
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
        int pi=cnt[i][i],pj=cnt[j][j],pk=cnt[k][k];
        int a=cnt[i][j],b=cnt[i][k],c=cnt[j][k],d=corr[i][j][k];
        int v[2][2][2]={{{total-pi-pj-pk+a+b+c-d,pk-b-c+d},{pj-a-c+d,c-d}},
                        {{pi-a-b+d,b-d},{a-d,d}}};
        for(int x=0;x<2;x++)for(int y=0;y<2;y++)for(int z=0;z<2;z++){
            int& best=caps[gap][2*i+x][2*j+y][2*k+z];
            best=max(best,v[x][y][z]);
        }
    }
}

void walk(int j,int low){
    if(j==steps){offer(pool[j]);return;}
    for(int h=low;h<=low+1+low%2;h++){
        auto& dest=pool[j+1];
        dest.clear();
        for(int x:pool[j])if(unsigned(heights[x][j]-h)<=1)dest.push_back(x);
        // A descendant can only lose words. Later check every retained
        // maximum is at least the threshold, so nothing larger was skipped.
        if(dest.size()>threshold)walk(j+1,h);
    }
}

// Use a fixed left prefix for each gap: empty, 1, or 00.
// Bit 1 is the letter 1 and bit 0 the letter 2, expanding as 00.
void build(int ones){
    steps=(2*n-ones+gap)/2;
    assert(steps<=n+1);
    pool[0].clear();
    for(int x=0;x<size;x++)if(__builtin_popcount(x)==ones){
        pool[0].push_back(x);
        int a[2*n+2]={},m=gap;
        if(gap==1)a[0]=1;
        for(int j=0;j<n;j++)if(x>>j&1)a[m++]=1;else m+=2;
        assert(m/2==steps);
        int y=0;
        for(int j=0;j<steps;j++)heights[x][j]=y+=a[j]+a[m-1-j];
    }
    if(pool[0].size()>threshold)walk(0,0);
}

void prepare(){
    for(int k=0;k<=n;k++)build(k);
    auto& b=caps[gap];
    int low=size,high=0,count=0;
    for(int i=0;i<labels;i++)for(int j=0;j<labels;j++)for(int k=0;k<labels;k++)
        if(i/2<j/2 && j/2<k/2){
            int v=b[i][j][k];
            low=min(low,v);high=max(high,v);++count;
            b[i][j][k]=b[i][k][j]=b[j][i][k]=b[j][k][i]=b[k][i][j]=b[k][j][i]=10*v;
        }
    assert(count==7752 && low>=threshold && high<=884);
    constexpr int minCap[]={454,466,344},maxCap[]={884,884,876};
    assert(low==minCap[gap] && high==maxCap[gap]);
    cerr<<"gap "<<gap<<" masks "<<count<<" min "<<low<<" max "<<high<<'\n';
}

// Maximize the sum of truncated prices over complete adaptive trees.
// Given the first two replies, optimize the last address, then fold the
// second reply before optimizing its address, and likewise at the root.
int total(const Caps& b,int p){
    int last[labels][labels]={};
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int x=0;x<2;x++)for(int y=0;y<2;y++){
        int u=2*i+x,v=2*j+y,best=0;
        for(int k=0;k<n;k++)if(k!=i && k!=j)
            best=max(best,min(p,b[u][v][2*k])+min(p,b[u][v][2*k+1]));
        last[u][v]=last[v][u]=best;
    }
    int answer=0;
    for(int i=0;i<n;i++){
        int subtotal=0;
        for(int x=0;x<2;x++){
            int best=0;
            for(int j=0;j<n;j++)if(j!=i)
                best=max(best,last[2*i+x][2*j]+last[2*i+x][2*j+1]);
            subtotal+=best;
        }
        answer=max(answer,subtotal);
    }
    return answer;
}
}

// For the simultaneous variant, keep a common triple for all replies.
// Evaluate its piecewise linear clipped sum via its eight sorted caps.
namespace {
using Triple = array<int,8>;
vector<Triple> frontier(int g){
    vector<Triple> front;
    auto dominates=[](const Triple& a,const Triple& b){
        for(int i=0;i<8;i++)if(a[i]<b[i])return false;
        return true;
    };
    for(int i=0;i<19;i++)for(int j=i+1;j<19;j++)for(int k=j+1;k<19;k++){
        Triple a{};
        int h=0;
        for(int x:{0,1})for(int y:{0,1})for(int z:{0,1})
            a[h++]=caps[g][2*i+x][2*j+y][2*k+z];
        sort(a.begin(),a.end());
        if(any_of(front.begin(),front.end(),[&](auto b){return dominates(b,a);}))continue;
        front.erase(remove_if(front.begin(),front.end(),[&](auto b){return dominates(a,b);}),front.end());
        front.push_back(a);
    }
    return front;
}
int fixed(const vector<Triple>& ts,int p){
    int ans=0;
    for(const auto& a:ts){
        int sum=0;
        for(int v:a)sum+=min(p,v);
        ans=max(ans,sum);
    }
    return ans;
}
}
int main(int argc,char**argv){
    bool together=argc==2 && string(argv[1])=="--fixed";
    if(argc!=1 && !together)return 2;
    for(gap=0;gap<3;gap++)prepare();
    array<vector<Triple>,3> f;
    if(together)for(int g=0;g<3;g++)f[g]=frontier(g);
    for(int p=0;p<=8840;p++){
        std::cout<<p;
        for(int g=0;g<3;g++)std::cout<<' '<<(together?fixed(f[g],p):total(caps[g],p));
        std::cout<<'\n';
    }
}
