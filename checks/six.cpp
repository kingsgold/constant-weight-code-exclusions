// Examine every possible exterior four-column. No use of walk scores.
#include <algorithm>
#include <bit>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
int main(){
    string id;int v,f,n;
    while(cin>>id>>v>>f>>n){
        int need[32]{};
        unsigned A=0,other=0;
        for(int b=0;b<n;b++){
            int k;if(!(cin>>k))return 2;
            unsigned m=0;
            for(int j=0;j<k;j++){
                int x;if(!(cin>>x)||x<0||x>=v)return 3;
                m|=1u<<x;
                if(k==5)need[x]++;
            }
            if(b<f){if(k==6)A=m;else other=m;}
        }
        if(!A)continue;
        if(v!=28||popcount(A)!=6||popcount(other&A)!=popcount(other)-2)return 4;
        int cross=0,best=100,legal=0,feasible=0;
        vector<int> ext;
        for(int x=0;x<v;x++){
            if(A>>x&1)cross+=need[x];
            else ext.push_back(x);
        }
        for(int i:ext)for(int j:ext)if(j>i)
        for(int k:ext)if(k>j)for(int l:ext)if(l>k){
            unsigned B=(1u<<i)|(1u<<j)|(1u<<k)|(1u<<l);
            if(popcount(B&other)>1)continue;
            legal++;
            int required=need[i]+need[j]+need[k]+need[l]-4;
            best=min(best,required);
            feasible+=required<=cross;
        }
        cout<<id<<" "<<legal<<" "<<best<<" "<<cross<<" "<<feasible<<"\n";
    }
    return cin.eof()?0:5;
}
