// For each smooth exponent tuple find the maximum number of local divisors
// not rejected by 3,5,7, uniformly over the other factor's residue mod 105.
#include <array>
#include <algorithm>
#include <numeric>
#include <iostream>
using namespace std;
constexpr int M=105; using Hist=array<int,M>;
void addmul(Hist &out,const Hist &in,int p){for(int r=0;r<M;r++)out[r*p%M]+=in[r];}
int main(){
 int ts[48],tcount=0;for(int t=0;t<M;t++)if(gcd(t,M)==1)ts[tcount++]=t;
 if(tcount!=48)return 1;
 array<array<int,M>,48> ok{}; for(int t=0;t<48;t++)for(int z=0;z<M;z++)ok[t][z]=gcd(2*ts[t]*z+1,M)==1;
 Hist x{},one{};one[1]=1;
 int pa=1;
 for(int a=0;a<=30;a++){
  addmul(x,one,pa);pa=pa*2%M;Hist y{};int pb=1;
  for(int b=0;b<=18;b++){
   addmul(y,x,pb);pb=pb*3%M;Hist z{};int pc=1;
   for(int c=0;c<=12;c++){
    addmul(z,y,pc);pc=pc*5%M;Hist v{};int pd=1;
    for(int d=0;d<=10;d++){
     addmul(v,z,pd);pd=pd*7%M;int h=0;
     for(int t=0;t<48;t++){int c0=0;for(int r=0;r<M;r++)c0+=v[r]*ok[t][r];h=max(h,c0);}
     cout<<a<<' '<<b<<' '<<c<<' '<<d<<' '<<h<<'\n';
    }
   }
  }
 }
}
