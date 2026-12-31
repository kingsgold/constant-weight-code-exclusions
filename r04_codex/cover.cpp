// Exact pair cover with vertex quotas. Each node selects one uncovered pair.
// There is no symmetry assumption and no fixed prefix beyond the frame itself.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <string>
using namespace std;
using Mask=uint32_t;
Mask bit(int i){return Mask(1)<<i;}
int pop(Mask &s){int i=countr_zero(s);s&=s-1;return i;}
struct Board{
    Mask free[32]{},eligible[2]{};
    int need[2][32]{};
    void take(Mask m,int kind){
        Mask r=m;
        while(r){
            int x=pop(r);
            if(!need[kind][x]||((m&~bit(x))&~free[x]))throw logic_error("illegal clique");
            if(--need[kind][x]==0)eligible[kind]&=~bit(x);
            free[x]&=~m;
        }
    }
};
int n,v,f;
vector<Mask> path,answer,input;
size_t cap,nodes,depth;
bool stop;
bool dfs(const Board &b);
bool add(const Board &b,Mask block,Mask opt,int left,int kind){
    if(!left){
        Board child=b; child.take(block,kind); path.push_back(block);
        bool found=dfs(child);path.pop_back();
        return found;
    }
    while(!stop&&popcount(opt)>=left){
        int x=pop(opt);
        if(add(b,block|bit(x),opt&b.free[x],left-1,kind))return true;
    }
    return false;
}
bool dfs(const Board &b){
    if(nodes>=cap){stop=true;return false;}
    nodes++; depth=max(depth,path.size());
    int best=1000000; Mask pairMask=0,options[2]{};
    for(int i=0;i<v;i++){
        if(popcount(b.free[i])!=3*b.need[0][i]+4*b.need[1][i])throw logic_error("quota");
        Mask rest=b.free[i]&~(bit(i)-1);
        while(rest){
            int j=pop(rest);
            Mask ends=bit(i)|bit(j);
            Mask common=b.free[i]&b.free[j];
            Mask a=(b.eligible[0]&ends)==ends?common&b.eligible[0]:0;
            Mask c=(b.eligible[1]&ends)==ends?common&b.eligible[1]:0;
            int m=popcount(a),l=popcount(c);
            int bound=m*(m-1)/2+l*(l-1)*(l-2)/6;
            if(!bound)return false;
            if(bound<best){best=bound;pairMask=ends;options[0]=a;options[1]=c;}
        }
    }
    if(!pairMask){
        if(path.size()!=size_t(n-f))throw logic_error("short solution");
        answer=path;return true;
    }
    for(int kind:{1,0})if(add(b,pairMask,options[kind],2+kind,kind))return true;
    return false;
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    cap=stoull(argv[1]);
    string name;
    while(cin>>name>>v>>f>>n){
        Board b;input.clear();answer.clear();path.clear();nodes=depth=0;stop=false;
        for(int i=0;i<v;i++)b.free[i]=(UINT32_MAX>>(32-v))^bit(i);
        for(int t=0;t<n;t++){
            int size;if(!(cin>>size))return 3;
            Mask m=0;
            for(int j=0;j<size;j++){int a;if(!(cin>>a)||a<0||a>=v)return 4;m|=bit(a);}
            if(popcount(m)!=size)return 5;
            Mask r=m;
            if(t<f)input.push_back(m);
            while(r){
                int i=pop(r);
                if(t<f){
                    if(((m^bit(i))&b.free[i])!=(m^bit(i)))return 6;
                    b.free[i]&=~m;
                }else{
                    if(size<4||size>5)return 7;
                    b.need[size-4][i]++;b.eligible[size-4]|=bit(i);
                }
            }
        }
        bool sat=dfs(b);
        cout<<"{\"name\":\""<<name<<"\",\"v\":"<<v<<",\"nodes\":"<<nodes
            <<",\"depth\":"<<depth<<",\"required\":"<<n-f<<",\"state\":\""
            <<(sat?"FOUND":stop?"BUDGET":"EXHAUSTED")<<"\"";
        if(sat){
            input.insert(input.end(),answer.begin(),answer.end());
            cout<<",\"cost\":0,\"blocks\":[";
            bool first=true;
            for(Mask m:input){
                cout<<(first?"[":",[");first=false;
                while(m){int i=pop(m);cout<<i<<(m?",":"");}
                cout<<"]";
            }
            cout<<"]";
        }
        cout<<"}"<<endl;
    }
    return cin.eof()?0:8;
}
