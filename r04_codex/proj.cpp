// Project order-three orbits, with one fixed point, to nine triples.
// mode 5 = five fixed mixed lines; mode 0..2 = fixed triples touched by the fixed-point 4-orbit.
#include <array>
#include <algorithm>
#include <iostream>
#include <vector>
#include <cstdint>
#include <string>
using namespace std;
using Vec=array<int,9>;
struct Row {
    Vec a{};
    int dbl=-1,k=0;
    vector<pair<int,int>> pairs;
};
array<int,81> lefts;
int mode,free0;
Vec want[6];
vector<Row> rows;
vector<int> use[9],through[81],fives;
vector<vector<int>> compatible;
vector<int> chosen;
uint64_t visits[20],leaves,budget,ticks;
bool done;
int key(int i,int j){return 9*min(i,j)+max(i,j);}
bool ok(int id){
    auto &r=rows[id];
    for(auto [a,v]:r.pairs)if(lefts[a]<v)return false;
    for(int j:chosen)if(!compatible[id][j])return false;
    return true;
}
void applyrow(int id,int sign){
    auto &r=rows[id];
    for(int j=0;j<9;j++)want[r.k][j]+=sign*r.a[j];
    for(auto [p,w]:r.pairs)lefts[p]+=sign*w;
    if(sign<0)chosen.push_back(id);else chosen.pop_back();
}
void singles(int rem,int edge=-1,int lower=0){
    if(done)return;
    if(++ticks>budget){done=true;return;}
    visits[chosen.size()]++;
    if(!rem){
        for(int x:lefts)if(x)throw logic_error("edge residue");
        for(int x:want[4])if(x)throw logic_error("degree residue");
        ++leaves;
        if(leaves<=5){
            cout<<"projection ";
            for(int i:chosen){for(int a:rows[i].a)cout<<a;cout<<" ";}
            cout<<"\n";
        }
        return;
    }
    if(edge<0||lefts[edge]==0){
        lower=0;edge=-1;
        int best=100;
        for(int j=0;j<81;j++)if(lefts[j]>0){
            int n=0;
            for(int i:through[j]){
                if(ok(i)&&++n>=best+lefts[j])break;
            }
            if(n<lefts[j])return;
            if(n-lefts[j]<best){best=n-lefts[j];edge=j;}
        }
        if(edge<0)throw logic_error("early completion");
    }
    for(int i:through[edge])if(i>=lower&&ok(i)){
        applyrow(i,-1);
        singles(rem-1,edge,i+1);
        applyrow(i,1);
    }
}
bool full[9];
int color[9];
// Pointwise stabilizer of the ordered five-orbit prefix. Swapping equal
// histories to put a greater multiplicity first strictly lowers the row id.
bool canonical(const Row &r){
    for(int j=1;j<9;j++)for(int i=0;i<j;i++){
        if(color[i]!=color[j]||r.a[i]>=r.a[j])continue;
        bool equal=true;
        for(int t:chosen)if(rows[t].a[i]!=rows[t].a[j]){equal=false;break;}
        if(equal)return false;
    }
    return true;
}
void doubles(int g,int rem){
    if(done)return;
    while(g<9&&full[g])g++;
    if(g==9){singles(rem);return;}
    if(++ticks>budget){done=true;return;}
    visits[chosen.size()]++;
    for(int i:use[g])if(ok(i)){
        applyrow(i,-1);
        doubles(g+1,rem-1);
        applyrow(i,1);
    }
}
void five(int first,int rem){
    if(done)return;
    if(!rem){
        doubles(free0,mode==5?9:10);
        return;
    }
    if(++ticks>budget){done=true;return;}
    visits[chosen.size()]++;
    int forced=0;
    for(int j=0;j<9;j++){
        if(want[5][j]<0 || want[5][j]>rem+(j>=free0&&!full[j]))return;
        if(want[5][j]>rem)forced++;
    }
    if(forced>rem)return;
    for(int l=first;l<(int)fives.size();l++){
        int i=fives[l];auto &r=rows[i];
        if(r.dbl>=0&&full[r.dbl])continue;
        bool bad=false;
        for(int j=0;j<9;j++)if(r.a[j]>want[5][j]){bad=true;break;}
        if(bad||!ok(i)||!canonical(r))continue;
        if(r.dbl>=0)full[r.dbl]=true;
        applyrow(i,-1);
        five(l+1,rem-1);
        applyrow(i,1);
        if(r.dbl>=0)full[r.dbl]=false;
    }
}
int main(int argc,char **argv){
    if(argc!=3)return 2;
    mode=stoi(argv[1]);budget=stoull(argv[2]);
    if(mode!=5&&(mode<0||mode>2))return 2;
    free0=mode==5?7:4;
    Vec anchor{};
    for(int i=0;i<9;i++){
        bool trip=i<2,mix=!trip&&i<free0;
        anchor[i]=mix?0:(mode!=5&&(i<mode||(i>=free0&&i<free0+3-mode)))?4:5;
        color[i]=10*(trip?1:mix?2:3)+anchor[i];
        want[5][i]=3+trip-(anchor[i]==5);
        want[4][i]=8-(i<free0)-(anchor[i]!=0)-want[5][i];
        for(int j=0;j<i;j++)lefts[key(i,j)]=3-(anchor[i]&&anchor[i]==anchor[j]);
    }
    for(int k:{5,4})for(int d=-1;d<9;d++){
        if(d!=-1&&d<free0)continue;
        for(int m=0;m<512;m++){
            if(__builtin_popcount(m)!=k-2*(d>=0)||(d>=0&&(m>>d&1)))continue;
            Row r;r.dbl=d;r.k=k;
            for(int j=0;j<9;j++){
                r.a[j]=d==j?2:(m>>j&1);
                for(int i=0;i<j;i++)if(r.a[i]*r.a[j]>0)r.pairs.push_back({key(i,j),r.a[i]*r.a[j]});
            }
            int index=rows.size();
            if(k==5)fives.push_back(index);
            else if(d>=0)use[d].push_back(index);
            else for(auto [p,w]:r.pairs)through[p].push_back(index);
            rows.push_back(r);
        }
    }
    compatible.assign(rows.size(),vector<int>(rows.size()));
    for(int i=0;i<(int)rows.size();i++)for(int j=0;j<(int)rows.size();j++){
        int z=0;for(int t=0;t<9;t++)z+=rows[i].a[t]*rows[j].a[t];
        compatible[i][j]=(z<=3);
    }
    five(0,5);
    cout<<(done?"BUDGET":"COMPLETE")<<" mode "<<mode<<" visits "<<ticks<<" leaves "<<leaves<<" levels";
    for(auto v:visits)cout<<" "<<v;
    cout<<endl;
}
