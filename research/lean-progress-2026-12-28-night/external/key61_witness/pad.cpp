#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
using I=__uint128_t;
U power(U a,U b,U p){
 U x=1;
 for(;b;b>>=1,a=I(a)*a%p)if(b&1)x=I(a)*x%p;
 return x;
}
// Each verified factor of p-1 must divide the order modulo every prime divisor of p.
// p-1 is squarefree. Rejecting unresolved candidates is allowed.
bool verified(U d,U u,U v,U w){
 U m=2*d*257*u*v*w,p=m+1;
 for(int r:{3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97})
   if(p%r==0)return false;
 if(power(2,m,p)!=1)return false;
 for(U r:{U(2),d,U(257),u,v,w}){
   if(r==1)continue;
   bool good=false;
   for(U a=2;a<15;a++){
     if(a>2&&power(a,m,p)!=1)return false;
     U x=power(a,m/r,p);
     if(x&&gcd(x-1,p)==1){good=true;break;}
   }
   if(!good)return false;
 }
 return true;
}
int main(){
 vector<U> ps;
 for(U p=257;p<=7000;p++){
   bool prime=true;
   for(U r=2;r*r<=p;r++) if(p%r==0){prime=false;break;}
   if(prime)ps.push_back(p);
 }
 if(ps[0]!=257)return 1;
 int count=0,bits=0;
 for(size_t i=3;i<ps.size();i++)
 for(size_t j=2;j<i;j++)
 for(size_t h=1;h<j;h++)
 for(U d:{1,19,23,29})if(verified(d,ps[h],ps[j],ps[i])){
   bits|=1<<(d%8);
   if(++count==6257408){
    cout<<"Padding "<<count<<", d-mask "<<bits<<", max prime "<<ps[i]<<endl;
    return bits==(2+8+32+128)?0:1;
   }
 }
 return 2;
}
