// Independent check using physical left/right slot strings. Filter
// directly on the heights, with no five-edge recursion or chord pruning.
#ifdef NDEBUG
#error "Keep assertions enabled"
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <stdexcept>
#include <vector>
using namespace std;
using Count = int64_t;
using Row = array<int,40>;
using List = vector<int>;
struct Known {
    array<string,2> side;
    array<int,24> y{};
    int price=0, weight=0;
};
vector<Known> words;
Count cost=0, sizeSum=0, highest=0, histories=0, visited[4]={};
vector<Row> tails[4];

void append(Known& a,int reply){
    int side=a.side[1].size()<a.side[0].size();
    a.side[side]+=reply==1?"1":"00";
}
void record(Known a,int w,int p){
    a.price=p;
    a.weight=w;
    cost+=Count(8)*w*p;
    sizeSum+=w;
    for(size_t j=0;j<min(a.side[0].size(),a.side[1].size());j++)
        a.y[j+1]=a.y[j]+(a.side[0][j]=='1')+(a.side[1][j]=='1');
    words.push_back(a);
}
void deal(int n,Known a,int w){
    int gap=abs(int(a.side[0].size())-int(a.side[1].size()));
    assert(gap<=1);
    if(!n || (n==1 && !gap)){
        for(int r=0;r<=n;r++){
            int p;
            if(!(cin>>p) || p<0 || p>8840)throw runtime_error("missing price");
            ++histories;
            auto b=a;
            if(n)append(b,1+r);
            record(b,w,p);
        }
    }else if(gap){
        for(int reply:{1,2}){auto b=a;append(b,reply);deal(n-1,b,w);}
    }else{
        // The reflected mixed pair has the same future strip counts.
        for(string s:{"11","22","12"}){
            auto b=a;
            append(b,s[0]-'0');append(b,s[1]-'0');
            deal(n-2,b,w*(s=="12"?2:1));
        }
    }
}
int group(const Known& a,int j,int t){
    int x=int(a.side[0].size())-j;
    int y=int(a.side[1].size())-j;
    assert(x>=0 && y>=0);
    int lo=min(x,y), hi=max(x,y);
    if(t==1){assert(hi<=1 && !lo);return hi?2:0;}
    if(t==2 && hi==1 && !lo && a.side[x?0:1][j]=='0')return 2;
    if(!lo){assert(hi==1 || hi==2);return hi==1?0:4;}
    if(t==3){
        if(hi==2){assert(lo==1);return 3;}
        if(a.side[0][j]=='1' || a.side[1][j]=='1')return 2;
    }
    assert(lo==1 && hi==1 && a.side[0][j]=='0' && a.side[1][j]=='0');
    return 1;
}
struct Item {int p, w;};
void check(int j,int lower,const List& matching){
    int i=20-j-(lower+1)/2;
    if(i>1){
        for(int h=lower;h<=lower+1+lower%2;h++){
            List sub;
            for(int ix:matching){
                const auto& a=words[ix];
                assert(min(a.side[0].size(),a.side[1].size())>size_t(j));
                if(unsigned(a.y[j+1]-h)<=1)sub.push_back(ix);
            }
            if(!sub.empty())check(j+1,h,sub);
        }
        return;
    }
    int t=2*i+lower%2;
    assert(1<=t && t<=3);
    visited[t]++;
    vector<Item> list[5];
    for(int ix:matching){
        const auto& a=words[ix];
        list[group(a,j,t)].push_back({a.price,a.weight});
    }
    for(const auto& row:tails[t]){
        Count value=0;
        for(int g=0;g<5;g++){
            const int* b=&row[8*g];
            if(!b[7])continue;
            for(auto [p,w]:list[g]){
                int bill=max({0,10*b[0]-p,10*b[1]-2*p,10*b[2]-3*p,10*b[3]-4*p,
                              10*b[4]-5*p,10*b[5]-6*p,10*b[6]-7*p,10*b[7]-8*p});
                value+=Count(bill)*w;
            }
        }
        highest=max(highest,value);
    }
}

int main(int argc,char**argv){
    if(argc!=2)return 2;
    ifstream in(argv[1]);
    for(auto& group:tails){
        int n;
        if(!(in>>n) || n<1 || n>1000)return 3;
        group.resize(n);
        for(auto& row:group)for(int& x:row)if(!(in>>x) || x<0 || x>7072)return 4;
    }
    deal(20,{},1);
    string more;
    if(cin>>more || !cin.eof() || in>>more || !in.eof())return 5;
    assert(histories==127469 && sizeSum==(1<<20));
    List all;
    for(int k=0;k<int(words.size());k++)all.push_back(k);
    check(0,0,all);
    for(auto x:visited)cout<<x<<' ';
    cout<<cost<<' '<<highest<<'\n';
}
