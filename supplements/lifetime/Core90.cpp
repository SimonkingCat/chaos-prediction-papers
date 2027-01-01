// Exhaustive positive certificate, C++17 with 128-bit masks.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <vector>
#include <stdexcept>
using namespace std;
using Set=bitset<2464>;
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
    array<int,20> rows{};
    Proof():n(9),b(2),k(9),d(3),N((1<<n)-1),hit(N+1),both(N+1){
        for(int x=1;x<=N;x++)
            if(weight(x)==d+1)V.push_back(x);
        if(V.size()>=128)throw logic_error("mask");
        codes({0},1,b);
        for(int x:V)both[x]=hit[x]&hit[N^x];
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
        if(kept>=int(Set().size()))throw logic_error("space");
        for(int x=0;x<=N;x++)if(covered(x))hit[x].set(kept);
        kept++;
    }
    void rec(int j,int p,Mask pool,const Set& H){
        Mask A=valid[p]&pool;
        while(A){
            int l=index0(A),x=V[l];A&=A-1;
            rows[j]=x;
            nodes[j]++;
            Set G=H&both[x];
            if(G.none()){
                cerr<<"failed";
                for(int i=0;i<=j;i++)cerr<<" "<<rows[i];
                cerr<<endl;
                throw logic_error("inconclusive");
            }
            if(j+1<k)rec(j+1,p&~(x^(x>>1)),pool&keep[p][l],G);
        }
    }
    void run(){
        rec(0,(1<<(n-1))-1,(Mask(1)<<V.size())-1,hit[0]);
        if(total!=43435 || kept!=2460 || V.size()!=126 || nodes[8]!=1550720357)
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
