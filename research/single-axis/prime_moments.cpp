#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using Z=__uint128_t;constexpr U S=1000000000000000000ULL;
U up(Z a,Z b){return (a+b-1)/b;}
int main(){
 const int Q=1<<29;
 vector<bool> comp((Q>>1)+1);
 for(int p=3;p<=Q/p;p+=2)if(!comp[p>>1])for(int64_t j=(int64_t)p*p;j<=Q;j+=2*p)comp[j>>1]=true;
 U n=0,s1=0,s2=0,s3=0;
 for(U q=513;q<Q;q+=2)if(!comp[q>>1]){
  n++;s1+=up(S,q);s2+=up(S,Z(q-1)*(q-1));s3+=up(S,Z(q-1)*(q-1)*(q-1));
 }
 cout<<n<<" "<<s1<<" "<<s2<<" "<<s3<<"\n";
}
