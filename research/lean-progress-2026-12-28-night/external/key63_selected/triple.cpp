#define DRIVER
#include "package/block.cpp"
#include <omp.h>
static const U Y=1000000000000ULL;
static const U D=1000000000000ULL;
int main(){
 prepare();
 vector<U> v={1};
 for(int r:primes){
   if(r>=31)break;
   int k=v.size();
   for(int i=0;i<k;i++){U n=v[i];while(n<=Y/r){n*=r;v.push_back(n);}}
 }
 sort(v.begin(),v.end());
 int N=v.size();
 vector<pair<int,int>> edges;
 vector<U> tau(N,1),weight(N,W/2);
 int c[]={120,120,120,120,200,205,209,196,234,235};
 for(int j=0;j<10;j++){
  U p=primes[j],h=0;
  for(int i=0;i<N;i++){
    if(v[i]%p==0){
      while(v[h]<v[i]/p)h++;
      assert(v[h]*p==v[i]&&h<(U)i);edges.emplace_back(i,h);
      tau[i]+=tau[h];assert(tau[i]<65536);
      weight[i]=I(weight[i])*(p-1)*c[j]/(p*120);
    }else weight[i]=I(weight[i])*(p*120-c[j])/(p*120);
  }
 }
 I mt=0,mt2=0;
 for(int i=0;i<N;i++){
  weight[i]/=v[i];
  mt+=I(weight[i])*tau[i];mt2+=I(weight[i])*tau[i]*tau[i];
 }
 
 cout<<"moments "<<U(mt)<<" "<<U(mt2/1000)<<endl;
 cerr<<"start "<<N<<" "<<edges.size()<<endl;
 auto cap=[](U q){return q==31?212:q==37?218:q<=59?223:q<=71?220:q<=89?215:q<=101?211:q<=127?204:q<=157?196:q<=181?190:q<=211?186:q<=251?182:q<=307?178:q<=409?174:q<=503?171:q<=677?168:q<=881?165:q<=1021?163:q<=1217?162:160;};

 vector<uint16_t> H(N);
 for(int r=1;r<105;r++)if(gcd(105,r)==1){
   vector<uint16_t> a(N);int f[105];
   for(int k=0;k<105;k++)f[k]=gcd(2*k*r+1,105)==1;
   for(int i=0;i<N;i++)a[i]=f[v[i]%105];
   for(auto [i,t]:edges)a[i]+=a[t];
   for(int i=0;i<N;i++)H[i]=max(H[i],a[i]);
 }
 vector<U> hist(65536);for(int i=0;i<N;i++)hist[H[i]]+=weight[i];
 vector<array<int,3>> jobs;
 // Products <= 180000 yield a finite set of triples.
 for(int p:primes) if(p>=31)
  for(int q:primes) if(q>p && U(p)*q*q<=180000)
   for(int r:primes){if(U(p)*q*r>180000)break;if(r>q)jobs.push_back({p,q,r});}
 cerr<<"jobs "<<jobs.size()<<endl;
 vector<U> inv;
 for(U p:primes)if(p>2 && p<800){
   U a=1;for(int j=0;j<6;j++)a*=2-p*a;
   assert(a*p==1);inv.push_back(a);inv.push_back(UINT64_MAX/p);
 }
 // Assume eligibility only when no prime <800 excludes it.
 #pragma omp parallel for schedule(dynamic,1)
 for(int j=0;j<int(jobs.size());j++){
   auto [p,q,r]=jobs[j];U R=U(p)*q*r,h=U(p-1)*(q-1)*(r-1),cp=U(cap(p))*cap(q)*cap(r);
   assert(2*Y*R+1<UINT64_MAX);
   vector<uint16_t> x(N);
   for(int i=0;i<N;i++){
     U f=2*v[i]*R+1;
     size_t k=0;while(k<inv.size()&&f*inv[k]>inv[k+1])k+=2;
     x[i]=(k==inv.size());
   }
   for(auto [i,k]:edges)x[i]+=x[k];
   // cost reduction: b*H -> b*H - cp/(R*1e6)*(H-x)
   I d=I(1000000)*R*h; I sum[5]={};
   for(int i=0;i<N;i++) {
     assert(x[i]<=H[i]);
     I old=I(cp)*R*H[i],cut=I(cp)*h*(H[i]-x[i]);
     if(old<=d/1000*10)continue;
     for(int b=0;b<5;b++){
       I t=d/1000*(10+2*b);
       if(old<=t)break;
       I term=min(cut,old-t)*weight[i];
       assert(sum[b]<=~I(0)-term);
       sum[b]+=term;
     }
   }
   #pragma omp critical
   {cout<<"t "<<p<<" "<<q<<" "<<r<<" "<<cp;for(I cost:sum)cout<<" "<<U(cost/(d*(W/F)));cout<<endl;}
 }
}
