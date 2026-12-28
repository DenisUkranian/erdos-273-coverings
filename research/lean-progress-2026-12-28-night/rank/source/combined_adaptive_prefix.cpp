// Exact finite prefix test of combined adaptive cap majorant.
// All unrepresented inner/rough mass and omitted labels charged separately.
#define DRIVER
#include "block.cpp"
#include <omp.h>
static const U Y=1000000000000ULL,G=1000000000000ULL,LP=1000000000000ULL;
int main(int argc,char**argv){
 int E=argc>1?atoi(argv[1]):2;int QMAX=argc>2?atoi(argv[2]):43;assert(E>=1&&E<=2);
 prepare();vector<U> v={1};for(int p:primes){if(p>=31)break;int k=v.size();for(int i=0;i<k;i++){U n=v[i];while(n<=Y/p){n*=p;v.push_back(n);}}}
 sort(v.begin(),v.end());int N=v.size();assert(N==1469549);
 vector<pair<int,int>>edges;vector<U>w(N,W/2),tau(N,1);vector<int>bi(N);
 int caps[]={120,120,120,120,200,205,209,196,234,235};
 for(int j=0;j<10;j++){U p=primes[j],h=0;for(int i=0;i<N;i++)if(v[i]%p==0){while(v[h]<v[i]/p)h++;assert(v[h]*p==v[i]&&h<(U)i);edges.emplace_back(i,h);w[i]=I(w[i])*(p-1)*caps[j]/(p*120);tau[i]+=tau[h];}else w[i]=I(w[i])*(p*120-caps[j])/(p*120);}
 I m1=0;for(int i=0;i<N;i++){w[i]/=v[i];m1+=I(w[i])*tau[i];U n=v[i];bi[i]=6*((n%2==0)+(n%4==0)+(n%8==0))+2*((n%3==0)+(n%9==0))+(n%5==0);}
 
 // Conditional p-power source. Exact small-factor source, necessary wheel
 // fallback for all larger factors, no machine overflow.
 auto coeff=[&](U d,U vv,U q){
   I l=I(d)*vv;
   if(l<=10000000ULL)return src(U(l),q);
   I nn=2*l*q+1;bool ok;
   if(l<=10000000000ULL)ok=pass(U(nn));
   else if(nn<=UINT64_MAX){ok=true;U f=U(nn);for(U p:{3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113})if(f%p==0){ok=false;break;}}
   else{U f=(2*U(l%105)*(q%105)+1)%105;ok=gcd(f,U(105))==1;}
   return (ok?ce(G,q):0)+ce(G,q*(q-1));
 };

 auto out128=[](I x){if(!x){cout<<"0";return;}string s;while(x){s.push_back(char('0'+x%10));x/=10;}reverse(s.begin(),s.end());cout<<s;};
 auto mul=[](I a,I b){assert(!a||b<=I(-1)/a);return a*b;};
 auto ceilI=[](I a,I b){assert(b);return a/b+(a%b!=0);};
 auto power=[&](I a,int k){I z=1;while(k--)z=mul(z,a);return z;};
 I mom[4]={};for(int i=0;i<N;i++)for(int k=1;k<=4;k++)mom[k-1]+=mul(w[i],power(tau[i],k));
 cout<<"moments";for(I z:mom){cout<<" ";out128(z);}cout<<endl;

 vector<U> qs={31,37,41,43};while(qs.back()>U(QMAX))qs.pop_back();assert(!qs.empty());
 vector<vector<U>> fixed,adapt;const int base=E+1;
 for(int ji=int(qs.size())-1;ji>=0;ji--){
  U q=qs[ji],c=q==31?212:q==37?218:223;
  vector<U> V={1};for(int k=0;k<ji;k++){int L=V.size();U pw=1;for(int e=1;e<=E;e++){pw*=qs[k];for(int s=0;s<L;s++){assert(V[s]<=UINT64_MAX/pw);V.push_back(V[s]*pw);}}}
  int S=V.size();cerr<<"start backward q "<<q<<" states "<<S<<endl;
  vector<vector<U>> Z(S,vector<U>(N));
  #pragma omp parallel for schedule(static)
  for(int s=0;s<S;s++){auto&z=Z[s];for(int i=0;i<N;i++)z[i]=coeff(v[i],V[s],q);for(auto [i,j]:edges)z[i]+=z[j];}
  for(int k=1;k<S;k*=base)for(int s=0;s<S;s++)if((s/k)%base)for(int i=0;i<N;i++)Z[s][i]+=Z[s-k][i];
  vector<vector<U>> nf(S,vector<U>(N)),na(S,vector<U>(N));
  U den=E==1?q:q*q;
  #pragma omp parallel for schedule(static)
  for(int s=0;s<S;s++)for(int i=0;i<N;i++){
    U z=Z[s][i];I a=I(c)*z,b=I(c-100)*G;
    U loss=a>b?ce(a-b,100):0;
    if(ji==int(qs.size())-1){nf[s][i]=na[s][i]=loss;continue;}
    auto delta=[&](const vector<vector<U>>&F){
       U f0=F[s][i],f1=F[s+S][i];assert(f1>=f0);
       if(E==1)return I(f1-f0);
       U f2=F[s+2*S][i];assert(f2>=f1);return I(q-1)*(f1-f0)+(f2-f0);
    };
    I Df=delta(fixed),Da=delta(adapt);
    U f=ce(I(c)*Df,I(100)*den);
    nf[s][i]=loss+fixed[s][i]+f;
    U u;
    if(a>=b)u=ce(I(c)*Da,I(100)*den);
    else {
      assert(z<G);u=ce(I(G)*Da,I(G-z)*den);
      I h=(b-a)*den;
      if(I(c)*Da>=h)u=max(u,ce(I(c)*Da-h,I(100)*den));
    }
    na[s][i]=loss+adapt[s][i]+u;assert(na[s][i]<=nf[s][i]);
  }
  fixed.swap(nf);adapt.swap(na);
  I sum[2][24]={};I reduction=0;for(int i=0;i<N;i++){sum[0][bi[i]]+=I(w[i])*fixed[0][i];sum[1][bi[i]]+=I(w[i])*adapt[0][i];reduction+=I(w[i])*(fixed[0][i]-adapt[0][i]);}
  cout<<"q "<<q<<" E "<<E<<" costs ";for(int k=0;k<2;k++)for(int j=0;j<24;j++)cout<<" "<<ce(sum[k][j],I(LP)*1000);cout<<" gain "<<U(reduction/(I(LP)*1000))<<endl;
 }
}
