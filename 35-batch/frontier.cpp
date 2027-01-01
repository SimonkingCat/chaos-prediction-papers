// Common band tails for three probes fixed as a batch after the first 20 replies.
// Compile C++17 with assertions enabled.
#ifdef NDEBUG
#error "Do not disable assertions"
#endif
#include <array>
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
#include <cstdint>
using namespace std;
namespace {
constexpr int n = 19;
using Profile = array<int,8>;
using Tail = array<int,40>;
using Heights = array<int8_t,24>;
constexpr int countWords = 1<<n;
vector<Heights> Y(5*countWords);
vector<int> pool[24][5];
int steps,kind;
long long leafCount,measured;
vector<Tail> all;
bool leq(const Tail& a,const Tail& b){
    for(int i=0;i<40;i++) if(a[i]>b[i])return false;
    return true;
}
Profile scores(const vector<int>& w){
    int total=int(w.size());
    // cnt[i][j] and corr[i][j][k] are first, second and third moments
    // of the binary replies. Only entries with increasing indices are used.
    Profile res{};
    if(total<2){res.fill(total);return res;}
    int cnt[n][n]={},corr[n][n][n]={};
    for(int x:w)for(int p=x;p;p&=p-1){
        int i=__builtin_ctz(p);
        ++cnt[i][i];
        for(int q=p&(p-1);q;q&=q-1){
            int j=__builtin_ctz(q);
            ++cnt[i][j];
            for(int r=q&(q-1);r;r&=r-1)++corr[i][j][__builtin_ctz(r)];
        }
    }
    // Sort the eight cell sizes for each possible unordered triple.
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
        int pi=cnt[i][i],pj=cnt[j][j],pk=cnt[k][k];
        int a=cnt[i][j],b=cnt[i][k],c=cnt[j][k],d=corr[i][j][k];
        int v[8]={total-pi-pj-pk+a+b+c-d,pk-b-c+d,pj-a-c+d,c-d,
                  pi-a-b+d,b-d,a-d,d};
        // Eight-input sorting network, in descending order.
        auto compare=[&](int l,int r){
            int x=v[l],y=v[r];
            v[l]=max(x,y); v[r]=min(x,y);
        };
        compare(0,2);compare(1,3);compare(4,6);compare(5,7);
        compare(0,4);compare(1,5);compare(2,6);compare(3,7);
        compare(0,1);compare(2,3);compare(4,5);compare(6,7);
        compare(2,4);compare(3,5);
        compare(1,4);compare(3,6);
        compare(1,2);compare(3,4);compare(5,6);
        int partial=0;
        for(int j=0;j<8;j++){
            partial+=v[j];
            res[j]=max(res[j],partial);
        }
    }
    assert(res[7]==total && is_sorted(res.begin(),res.end()) && res[0]<=884);
    return res;
}
// Testing against the total in place of each profile coordinate is
// safe for pruning. Actual profiles are componentwise no larger.
void finish(){
    ++leafCount;
    Tail z;
    for(int g=0;g<5;g++)fill_n(z.begin()+8*g,8,int(pool[steps][g].size()));
    for(const auto& b:all)if(leq(z,b))return;
    ++measured;
    for(int g=0;g<5;g++){
        auto p=scores(pool[steps][g]);
        copy(p.begin(),p.end(),z.begin()+8*g);
    }
    for(const auto& b:all)if(leq(z,b))return;
    all.erase(remove_if(all.begin(),all.end(),[&](const auto& b){return leq(b,z);}),all.end());
    all.push_back(z);
}
void walk(int j,int lower){
    if(j==steps){finish();return;}
    for(int v=lower;v<=lower+1+(lower%2!=0);v++){
        bool live=false;
        for(int g=0;g<5;g++){
            auto &w=pool[j+1][g];w.clear();
            for(int x:pool[j][g])if(unsigned(Y[g*countWords+x][j]-v)<=1)w.push_back(x);
            live|=!w.empty();
        }
        if(live)walk(j+1,v);
    }
}
// Groups A (with reply 1 if one read remains), B, C or CA, CC, A (reply 2).
void start(int k){
    int i=kind/2,d=kind%2;
    // k is the remaining number of ones relative to the current even height.
    assert(-1<=k && k<=20);
    steps=19+i-(k+1)/2;
    for(int g=0;g<5;g++){
        auto &w=pool[0][g];w.clear();
        // At i=0 no B history survives. At t=0 neither B nor C can occur.
        if((g==4 && !i) || (g==1 && !i) || (g==2 && !kind) || (g==3 && kind!=3))continue;
        bool c=(g==2 || g==3);
        int y0=c?1-2*d:0;
        bool prepend=(i&&(g==0||g==4)) || (kind==3&&c);
        bool firstIsOne=prepend&&(g==0||g==2);
        int ones=k-y0-firstIsOne;
        if(ones<0||ones>n)continue;
        for(int x=0;x<countWords;x++)if(__builtin_popcount(x)==ones){
            w.push_back(x);
            int a[2*n+4]={},m=0;
            if(g==1)m++;  // pending left zero
            if(prepend){ if(firstIsOne)a[m++]=1;else m+=2; }
            for(int l=0;l<n;l++)if(x>>l&1)a[m++]=1;else m+=2;
            if(g==1||c)m++; // pending right zero
            assert(m/2==steps);
            int y=y0;
            for(int j=0;j<steps;j++)Y[g*countWords+x][j]=y+=a[j]+a[m-1-j];
        }
    }
    walk(0,-d);
}
void run(){
    all.clear();leafCount=measured=0;
    // All integers from -1 to 20, starting in the middle to improve pruning.
    for(int t=0;t<=21;t++)start(t%2?10-(t+1)/2:10+t/2);
    assert(leafCount==(1LL<<(19+kind/2+kind%2)));
    sort(all.begin(),all.end());
    cout<<all.size()<<'\n';
    for(auto &v:all){
        for(int j=0;j<40;j++)cout<<v[j]<<(j==39?'\n':' ');
    }
    cout.flush();
    cerr<<kind<<" leaves "<<leafCount<<" measured "<<measured<<" full "<<all.size()<<endl;
}
}
int main(int argc,char** argv){
    if(argc==1){ for(kind=0;kind<4;kind++)run(); return 0; }
    if(argc!=2 || argv[1][0]<'0' || argv[1][0]>'3' || argv[1][1])return 2;
    kind=argv[1][0]-'0';
    run();
}
