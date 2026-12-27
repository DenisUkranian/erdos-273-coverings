// Independent Eratosthenes-style sieve of distinct quotients floor(n/i).
#include <bits/stdc++.h>
using namespace std;using U=uint64_t;
U primepi(U n){
 U k=sqrtl((long double)n);while ((k+1)*(k+1)<=n)++k;while(k*k>n)--k;
 vector<U> small(k+1),large(k+1);
 for(U i=1;i<=k;i++){small[i]=i-1;large[i]=n/i-1;}
 for(U p=2;p<=k;p++)if(small[p]>small[p-1]){
  U before=small[p-1],q=p*p;
  U top=min(k,n/q);
  for(U i=1;i<=top;i++){
   U w=n/(i*p);
   U old=(w<=k?small[w]:large[i*p]);
   if(old<before||large[i]<old-before)abort();
   large[i]-=old-before;
  }
  for(U j=k;j>=q;j--){U old=small[j/p];if(old<before||small[j]<old-before)abort();small[j]-=old-before;}
 }
 return large[1];
}
int main(int argc,char**argv){
 unsigned J,k;U l,r,c,p;int n=0;
 int end=argc>1?atoi(argv[1]):33;
 while(cin>>J>>k>>l>>r>>c>>p){
  if(J>=end)break;
  auto q=primepi(r);
  if(q!=p){cerr<<"FAIL "<<r<<" "<<p<<" "<<q<<'\n';return 1;}
  n++;
  if(k==16)cerr<<"verified through 2^"<<J+1<<'\n';
 }
 cout<<"PASS "<<n<<" prime-count endpoints\n";
}
