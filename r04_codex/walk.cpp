// Fixed-defect local search. Never treats an exhausted budget as a refutation.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
struct Block { int k, a[6]; uint32_t bits; };
struct State {
    array<Block,56> b{};
    int cnt[32][32]{},ban[56][32]{},e=0;
    void add(int i,int x,int diff){
        auto &c=b[i];
        for(int j=0;j<c.k;j++){
            int z=c.a[j];
            if(z==x)continue;
            int &m=cnt[x][z];
            e+=diff==1?m:1-m;
            m+=diff; cnt[z][x]=m;
        }
    }
    void swap_pts(int i,int a,int j,int d){
        int x=b[i].a[a],y=b[j].a[d];
        add(i,x,-1);add(j,y,-1);
        swap(b[i].a[a],b[j].a[d]);
        uint32_t bit=(1u<<x)|(1u<<y);
        b[i].bits^=bit;b[j].bits^=bit;
        add(i,y,1);add(j,x,1);
    }
    void init(int n){
        for(int i=0;i<n;i++){
            auto &c=b[i];
            for(int a=0;a<c.k;a++){
                int x=c.a[a];
                c.bits|=1u<<x;
                for(int d=0;d<a;d++){
                    int y=c.a[d];
                    e+=cnt[x][y]++;
                    cnt[y][x]++;
                }
            }
            if(popcount(c.bits)!=c.k)throw logic_error("duplicate");
        }
    }
    int loss(int i,int x,int y) const {
        int z=0;auto &c=b[i];
        for(int j=0;j<c.k;j++){
            int u=c.a[j];
            if(u!=x)z+=cnt[y][u]-cnt[x][u]+1;
        }
        return z;
    }
};
int main(int argc,char **argv){
    if(argc!=3)return 2;
    int reps=stoi(argv[1]),steps=stoi(argv[2]);
    string key;int v,f,n;
    while(cin>>key>>v>>f>>n){
        State base{};
        for(int i=0;i<n;i++){
            auto &c=base.b[i];
            if(!(cin>>c.k)||c.k<2||c.k>6)return 3;
            for(int a=0;a<c.k;a++)if(!(cin>>c.a[a])||c.a[a]<0||c.a[a]>=v)return 4;
        }
        base.init(n);
        State best=base;
        vector<int> hist;
        long long done=0;
        for(int r=0;r<reps && best.e;r++){
            mt19937 rand(20261229u+7919u*r);
            State s=base;
            if(key!="AG"){
                for(int t=0;t<4000;t++){
                    int i=f+rand()%(n-f),j=f+rand()%(n-f);
                    auto &c=s.b[i],&d=s.b[j];
                    if(c.k!=d.k)continue;
                    int p=rand()%c.k,q=rand()%d.k;
                    if((c.bits>>d.a[q]&1)||(d.bits>>c.a[p]&1))continue;
                    s.swap_pts(i,p,j,q);
                }
            }
            int low=s.e;
            if(low<best.e)best=s;
            for(int t=1;t<=steps&&s.e;t++){
                done++;
                // Pick a movable incidence of an over-covered pair.
                int i=f+rand()%(n-f),p=-1;
                if(t==1){
                    int worst=0;
                    for(int u=f;u<n;u++)for(int a=0;a<s.b[u].k;a++){
                        auto &c=s.b[u];
                        int hits=0;
                        for(int z=0;z<c.k;z++)hits+=s.cnt[c.a[a]][c.a[z]]>1;
                        if(hits>worst){worst=hits;i=u;p=a;}
                    }
                }
                for(int off=0;off<n-f&&p<0;off++){
                    auto &c=s.b[i];
                    int a0=rand()%c.k;
                    for(int a=0;a<c.k&&p<0;a++){
                        int z=(a+a0)%c.k;
                        for(int b=0;b<c.k;b++)if(s.cnt[c.a[z]][c.a[b]]>1){p=z;break;}
                    }
                    if(p<0&&++i==n)i=f;
                }
                if(p<0)throw logic_error("no conflict");
                int x=s.b[i].a[p],tied=0,bj=-1,bq=-1,bd=10000;
                for(int j=f;j<n;j++){
                    auto &d=s.b[j];
                    if(d.k!=s.b[i].k||(d.bits>>x&1))continue;
                    int common=popcount(d.bits&s.b[i].bits);
                    for(int q=0;q<d.k;q++){
                        int y=d.a[q];if(s.b[i].bits>>y&1)continue;
                        int diff=s.loss(i,x,y)+s.loss(j,y,x)-2*common;
                        if(diff>bd||((s.ban[i][y]>t||s.ban[j][x]>t)&&s.e+diff>=low))continue;
                        if(diff<bd)tied=0;
                        if(rand()%++tied==0){bj=j;bq=q;bd=diff;}
                    }
                }
                if(bj<0)continue;
                s.ban[i][x]=s.ban[bj][s.b[bj].a[bq]]=t+5+rand()%(9+r%9);
                int expected=s.e+bd;
                s.swap_pts(i,p,bj,bq);
                if(expected!=s.e)throw logic_error("delta");
                low=min(low,s.e); if(s.e<best.e)best=s;
            }
            hist.push_back(low);
        }
        cout<<"{\"name\":\""<<key<<"\",\"v\":"<<v<<",\"cost\":"<<best.e
            <<",\"steps\":"<<done<<",\"runs\":[";
        for(size_t i=0;i<hist.size();i++)cout<<(i?",":"")<<hist[i];
        cout<<"],\"blocks\":[";
        for(int i=0;i<n;i++){
            cout<<(i?",[":"[");auto &c=best.b[i];
            for(int a=0;a<c.k;a++)cout<<(a?",":"")<<c.a[a];
            cout<<"]";
        }
        cout<<"]}"<<endl;
    }
    return cin.eof()?0:5;
}
