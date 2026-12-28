#include <bits/stdc++.h>
#include <gmpxx.h>
using namespace std;
#ifdef NDEBUG
#error Assertions must be on.
#endif
using U=unsigned long;
using I=__int128_t;
static_assert(sizeof(U)==8);
const long V=1000000000;
bool keep(U a) {
 for (U p:{3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97})
  if(a%p==0)return a==p;
 U z=1,b=2;
 for(U m=a-1;m;m>>=1){
  if(m&1)z=__uint128_t(z)*b%a;
  b=__uint128_t(b)*b%a;
 }
 return z==1;
}
bool bigkeep(const mpz_class &a){
 for(U p:{3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97})
  if(mpz_divisible_ui_p(a.get_mpz_t(),p))return false;
 mpz_class z,b=2,m=a-1;
 mpz_powm(z.get_mpz_t(),b.get_mpz_t(),m.get_mpz_t(),a.get_mpz_t());
 return z==1;
}
long value(const string& line) {
 istringstream s(line);long n,h,t,q,c,k,count,u;
 s>>n;assert(s);
 if(!n)return V;
 s>>h>>t>>q>>c>>k>>count>>u;
 assert(s && 1<=n && n<=100000000000L && 1<=h && h<=t && t<=3456 && 31<=q && q<65536 && c>=135 && c<=185 && k>=0 && k<=20);
 vector<pair<long,long>> f;
 long num=1;
 for(long i=0;i<k;i++){
  long p;s>>p;assert(s && 31<=p && p<q);
  if(f.empty()||f.back().first!=p){assert(f.empty() || f.back().first>p);f.push_back({p,1});}
  f.back().second++;
 }
 for(auto [p,e]:f)num*=e;
 assert(num==count && count<=(1L<<k) && 0<=u && u<count);
 vector<U> d{1};
 long rem=n;
 for(U p:{2,3,5,7,11,17,19,23,29}){
  int size=d.size();U y=1;
  while(rem%p==0){
   rem/=p;y*=p;
   for(int i=0;i<size;i++)d.push_back(d[i]*y);
  }
 }
 assert(rem==1 && long(d.size())==t);
 long r=min(32L,count),sum=0;
 for(long l=0;l<r;l++){
  long idx=(u+l*count/r)%count;
  mpz_class B=2*q;
  for(auto [p,e]:f){
   for(int a=idx%e;a;a--)B*=p;
   idx/=e;
  }
  assert(idx==0);
  long a=0;
  if(B<=((ULONG_MAX-1)/n)){
   U b=B.get_ui();
   for(U i:d)a+=keep(i*b+1);
  } else {
   for(U i:d){
    mpz_class m=B*i+1;
    a+=mpz_fits_ulong_p(m.get_mpz_t())?keep(m.get_ui()):bigkeep(m);
   }
  }
  sum+=min(h,a);
 }
 long offset=(c-100)*(q-1);
 I D=(I(c)<<k)*h-offset;
 I top=I(c)*count*((q-1)*sum+r*h)-I(offset)*q*r;
 I bot=D*q*r;
 assert(bot>0 && top<=bot);
 return top<=0?0:long((V*top+bot-1)/bot);
}
int main(){
 vector<string> a;
 string s;while(getline(cin,s))a.push_back(s);
 assert(!a.empty() && a.size()<=1000000);
 long total=0,nonzero=0;
 #pragma omp parallel for schedule(dynamic,8) reduction(+:total,nonzero)
 for(size_t i=0;i<a.size();i++){
  long y=value(a[i]);total+=y;nonzero+=y>0;
 }
 cout<<a.size()<<" "<<total<<" "<<nonzero<<endl;
}
