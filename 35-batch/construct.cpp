// R57 shared 12-bit protocol. All 2^20 balanced prefixes are traversed.
// Directly expand the final 19 digits into slots. Never query the key.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <tuple>
#include <vector>
#ifdef NDEBUG
#error Keep assertions enabled.
#endif

using namespace std;
using Count = long long;
using Set = vector<int>;
constexpr int N = 19, TRIPLES = N*(N-1)*(N-2)/6;
constexpr Count D = 5497558139LL;
struct Row {
    int k;
    vector<int> height;
    int id[21][3]{};
};
array<Row,4096> rows;

void readRow(istream& f, Row& r){
    string path;
    assert(f >> r.k >> path);
    assert(r.k >= 0 && r.k <= 39 && int(path.size()) == (78-r.k)/2);
    int h = 0;
    r.height.clear();
    for(char c:path){
        assert(c >= '0' && c <= '2');
        h += c-'0';
        r.height.push_back(h);
    }
}
void load(){
    ifstream orig("bands54.txt"), changes("batch57.txt");
    for(Row& r:rows) readRow(orig,r);
    string extra;
    assert(!(orig >> extra) && orig.eof());
    int prev=0;
    for(int i=0;i<976;i++){
        int pos;
        assert(changes >> pos && pos>prev && pos<=4096);
        prev=pos;
        readRow(changes,rows[pos-1]);
    }
    assert(!(changes >> extra) && changes.eof());
}

using Profile = array<int,8*TRIPLES>;
vector<Profile> values(1);
map<tuple<int,int,Set>,int> indexOf;
// Position 0 is on the shorter end. The d unpaired slots are at the
// far end. All their 1s are already counted in 'ones', so append zeros.
int profile(Row& r,int ones,int d){
    int& id=r.id[ones][d];
    if(id) return id;
    int used=(40-ones-d)/2, k=r.k-ones;
    assert(used<=int(r.height.size()));
    Set lo(r.height.begin()+used,r.height.end());
    for(int& y:lo)y-=ones;
    auto [it,fresh]=indexOf.emplace(make_tuple(d,k,lo),int(values.size()));
    id=it->second;
    if(!fresh) return id;
    values.push_back({});
    if(k<0 || k>N) return id;
    int length=2*N-k+d;
    assert(int(lo.size())==length/2);
    Set words;
    for(int x=0;x<(1<<N);x++)if(__builtin_popcount(x)==k){
        // 1 expands to a single set slot. Digit 2 expands to 00.
        unsigned long long slots=0;
        int pos=0;
        for(int i=0;i<N;i++){
            int bit=x>>i&1;
            if(bit)slots|=1ULL<<pos;
            pos+=2-bit;
        }
        assert(pos+d==length);
        int y=0, j=0;
        for(;j<length/2;j++){
            y+=int(slots>>j&1)+int(slots>>(length-1-j)&1);
            if(y<lo[j] || y>lo[j]+1) break;
        }
        if(j==length/2) words.push_back(x);
    }
    // Increasing masks, then increasing projected reply within the mask.
    auto& p=values[id];
    int t=0;
    for(int c=2;c<N;c++)for(int b=1;b<c;b++)for(int a=0;a<b;a++){
        for(int x:words){
            int reply=(x>>a&1)+2*(x>>b&1)+4*(x>>c&1);
            ++p[t+reply];
        }
        t+=8;
    }
    assert(t==int(p.size()));
    return id;
}

struct Outcome {
    int hits=-1;
    array<int,4> zero{};
};
map<Set,Outcome> memo;
array<Count,24> sent{};
Count total=0, prefixes=0;
void finish(const Set& active,int ones,int d){
    Set key;
    for(int i:active)key.push_back(profile(rows[i],ones,d));
    sort(key.begin(),key.end());
    key.erase(unique(key.begin(),key.end()),key.end());
    auto [it,fresh]=memo.try_emplace(move(key));
    auto& result=it->second;
    if(fresh){
        Profile best{};
        for(int id:it->first){
            const auto& v=values[id];
            for(int t=0;t<int(v.size());t++)best[t]=max(best[t],v[t]);
        }
        for(int t=0;t<int(best.size());t+=8){
            int hits=accumulate(best.begin()+t,best.begin()+t+8,0);
            if(hits<=result.hits)continue; // Keep the smallest tied mask.
            result.hits=hits;
            result.zero={};
            for(int j=0;j<8;j++)if(!best[t+j])++result.zero[__builtin_popcount(j)];
        }
    }
    ++prefixes;
    total+=result.hits;
    for(int j=0;j<4;j++)sent[ones+j]+=result.zero[j];
}

// d is the gap between the two observed lengths in slots. On closing
// any new pair, the cumulative height equals all 1s read so far.
void visit(const Set& active,int n,int ones,int d){
    if(n==20){finish(active,ones,d);return;}
    int closed=(2*n-ones-d)/2;
    for(int bit:{0,1}){
        int next=ones+bit, w=2-bit, end=closed+min(d,w);
        Set keep;
        for(int i:active){
            const Row& r=rows[i];
            if(r.k<next || r.k>next+38-n) continue;
            assert(end<=int(r.height.size()));
            int j=closed;
            for(;j<end;j++) if(next<r.height[j] || next>r.height[j]+1)break;
            if(j==end)keep.push_back(i);
        }
        visit(keep,n+1,next,abs(d-w));
    }
}
int main(){
    load();
    Set active(4095);
    iota(active.begin(),active.end(),0);
    visit(active,0,0,0);
    assert(prefixes==(1<<20));
    // The last row predicts 277/161 for every step. It covers 21 or 22
    // ordinary 1s in the surviving class. The 16 unread digits are free.
    array<int,17> choose{1};
    for(int n=1;n<=16;n++)for(int j=n;j>0;j--)choose[j]+=choose[j-1];
    Count alive=0, uses=0;
    cout<<"sent by observed ones";
    for(int i=0;i<=23;i++){
        cout<<" "<<sent[i];
        uses+=sent[i];
        for(int k:{21,22})if(k>=i && k<=i+16)alive+=sent[i]*choose[k-i];
    }
    cout<<"\nprefixes "<<prefixes<<" survivorLeaves "<<uses
        <<"\ndecay "<<total<<" margin "<<total-D
        <<"\nsurvive "<<alive<<" margin "<<alive-D<<endl;
    assert(uses==682804 && total==5499771874LL && alive==9583291364LL);
    assert(total>=D && alive>=D);
}
