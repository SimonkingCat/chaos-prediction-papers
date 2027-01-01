// R91. Extends ../lifetime/Core90.cpp by checking the last row in parallel.
// Every set with fewer than ten rows extends to one with ten rows.
// A positive result for all ten-row sets therefore covers all smaller sets.
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <stdexcept>
using namespace std;
using Set=array<uint64_t,39>;
using Mask=__uint128_t;
static int weight(int x){return __builtin_popcount(x);}
static int index0(Mask x){
    return (uint64_t)x ? __builtin_ctzll((uint64_t)x) : 64+__builtin_ctzll((uint64_t)(x>>64));
}
struct Proof {
    int n,b,k,d,N;
    int total=0, kept=0;
    vector<int> V;
    vector<Set> hit,both;
    Mask valid[256]{},keep[256][128]{};
    long long nodes[20]{};
    Mask miss[2496]{};
    array<int,20> rows{};
    Proof():n(9),b(2),k(10),d(3),N((1<<n)-1),hit(N+1),both(N+1){
        for(int x=1;x<=N;x++)
            if(weight(x)==d+1)V.push_back(x);
        if(V.size()>=128)throw logic_error("mask");
        codes({0},1,b);
        for(size_t i=0;i<V.size();i++){
            int x=V[i];
            for(int t=0;t<39;t++){
                uint64_t g=hit[x][t]&hit[N^x][t];
                both[x][t]=g;
                for(int c=0;c<64;c++)if(!(g>>c&1))miss[t*64+c]|=Mask(1)<<i;
            }
        }
        for(int p=0;p<(1<<(n-1));p++){
            for(unsigned i=0;i<V.size();i++){
                int x=V[i],y=x;
                // p links adjacent positions whose previous columns agree.
                for(int j=0;j<n;j++){
                    int tr=(y>>1)&(~y)&p;
                    y^=tr|(tr<<1);
                }
                Mask bit=Mask(1)<<i;
                if(x==y)valid[p]|=bit;
                for(unsigned l=0;l<V.size();l++)if(y>=V[l] && i!=l)keep[p][l]|=bit;
            }
        }
    }
    void codes(vector<int> S,int start,int left){
        if(left){
            for(int x=start;x<(1<<(n-left+1));x++){
                bool reduced=true;
                for(int v:S)if((v^x)<x){reduced=false;break;}
                if(!reduced)continue;
                auto a=S;
                for(int v:S)a.push_back(v^x);
                codes(a,1<<(32-__builtin_clz(x)),left-1);
            }
            return;
        }
        total++;
        auto covered=[&](int x){
            for(int v:S)if(weight(v^x)<=d)return true;
            return false;
        };
        for(int x=0;x<=N;x++)if(weight(x)>=n-d && !covered(x))return;
        if(kept>=int(Set().size()*64))throw logic_error("space");
        for(int x=0;x<=N;x++)if(covered(x))hit[x][kept/64]|=uint64_t(1)<<(kept%64);
        kept++;
    }
    void rec(int j,int p,Mask pool,const Set& H){
        Mask A=valid[p]&pool;
        while(A){
            int l=index0(A),x=V[l];A&=A-1;
            rows[j]=x;
            nodes[j]++;
            int q=p&~(x^(x>>1));
            Mask rest=pool&keep[p][l];
            if(j==k-2){
                // Candidates that have no covering space seen so far.
                Mask Y=valid[q]&rest;
                nodes[j+1]+=__builtin_popcountll(Y)+__builtin_popcountll(Y>>64);
                for(int t=0;t<39&&Y;t++){
                    uint64_t g=H[t]&both[x][t];
                    while(g&&Y){Y&=miss[64*t+__builtin_ctzll(g)];g&=g-1;}
                }
                if(Y){
                    rows[j+1]=V[index0(Y)];
                    cerr<<"failed";
                    for(int i=0;i<=j+1;i++)cerr<<" "<<rows[i];
                    cerr<<endl;
                    throw logic_error("inconclusive");
                }
                continue;
            }
            Set G;
            uint64_t any=0;
            for(int t=0;t<39;t++)any|=G[t]=H[t]&both[x][t];
            if(!any){
                cerr<<"failed";
                for(int i=0;i<=j;i++)cerr<<" "<<rows[i];
                cerr<<endl;
                throw logic_error("inconclusive");
            }
            rec(j+1,q,rest,G);
        }
    }
    void run(){
        rec(0,(1<<(n-1))-1,(Mask(1)<<V.size())-1,hit[0]);
        if(total!=43435 || kept!=2460 || V.size()!=126 || nodes[8]!=1550720357 ||
           nodes[9]!=21706237706LL)
            throw logic_error("unexpected search size");
        cout<<"PASS n="<<n<<" b="<<b<<" d="<<d<<" k="<<k<<" spaces "<<total
            <<" kept "<<kept<<" rows";
        for(int j=0;j<k;j++)cout<<" "<<nodes[j];
        cout<<endl;
    }
};
int main(){
    Proof().run();
}
