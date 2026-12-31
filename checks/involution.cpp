// All integer fixed-column profiles meeting the stated necessary cuts.
// Cut counters test the local incidence inequalities, not design existence.
#include <iostream>
using namespace std;
int main(){
    for(int f:{2,4,6,8}){
        int base=0,local=0,left=0;
        for(int b=0;b<=2;b++)for(int q=0;q<=2;q++)
        for(int c=0;c<=1;c++)for(int h=0;h<=1;h++){
            if(b+q+2*c+2*h!=2)continue;
            int g=(32-f)/2;
            for(int u=0;u<=9&&6*u<=f*(f-1)/2;u++)
            for(int v=0;v<=1;v++)
            for(int x=0;x<=9-u;x++)
            for(int y=0;y<=g-q-x;y++){
                if(6*u+10*v+x+3*y+b!=f*(f-1)/2)continue;
                if((g-q-x-y)%2)continue;
                int a=(f+2*b+2*c-4*u-2*x)/2;
                if(a<0||a>2*b+c)continue;
                for(int w=0;w<=(g-q-x-y)/2;w++){
                    int z=(g-q-x-y)/2-w;
                    int d=9-u-x-w, e=44-v-y-z;
                    if(d<2*a||d%2||e<0||e%2)continue;
                    base++;
                    if(f==8){
                        if(w>0||(z>0&&a+c<2))continue;
                        local++;
                        if(c==0&&a==2&&v==0)continue;
                    }else{
                        if(u+v>1)continue;
                        if(f==6&&((u&&y>1)||(v&&b<2)||(y==4&&!c&&z+2*b<6)))continue;
                        local++;
                    }
                    left++;
                    cout<<"P "<<f<<" "<<b<<" "<<q<<" "<<c<<" "<<h<<" "<<u<<" "<<v<<" "
                        <<x<<" "<<y<<" "<<w<<" "<<z<<" "<<a<<"\n";
                }
            }
        }
        cout<<"C "<<f<<" "<<base<<" "<<local<<" "<<left<<"\n";
    }
}
