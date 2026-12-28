// Exact stronger smooth-divisor gate: CRT 105×11×13, optional single 17,19,23,29.
// Replaces only computed n states in the SAME original cap histogram, all
// others preserve original H. Counts actual d divisors, no extra modulus cutoff.
#include <bits/stdc++.h>
using namespace std;using U=uint64_t;using I=__uint128_t;
#ifdef NDEBUG
#error Assertions required
#endif
const int ps[]={2,3,5,7,11,13,17,19,23,29},caps[]={120,120,120,120,200,205,209,196,234,235};
const U W=1000000000000000000ULL,MOD=3234846615ULL; // 105*11*13*17*19*23*29
int main(int argc,char**argv){
 U N=argc>1?strtoull(argv[1],nullptr,10):1000000000ULL;assert(N<=10000000000ULL);
 assert(MOD==U(105)*11*13*17*19*23*29);vector<U> v={1};for(int p:ps){int k=v.size();for(int i=0;i<k;i++){U n=v[i];while(n<=N/p){n*=p;v.push_back(n);}}}sort(v.begin(),v.end());if(argc>2){v.clear();ifstream in(argv[2]);U n;while(in>>n){assert(n>0&&n<=N);v.push_back(n);}}
 vector<int> roots;for(int r=1;r<105;r++)if(gcd(r,105)==1)roots.push_back(r);assert(roots.size()==48);
 bool ok[48][105];for(int i=0;i<48;i++)for(int x=0;x<105;x++)ok[i][x]=gcd(2*roots[i]*x+1,105)==1;
 map<tuple<int,int,int>,U>agg;U cnt=0,weighted=0;I saving=0;
 for(U n:v){
  U rem=n,w=W/2;vector<uint32_t>d={1};for(int i=0;i<10;i++){
   int p=ps[i],c=caps[i],e=0;int k=d.size();U pp=1;while(rem%p==0){rem/=p;++e;pp=pp*p%MOD;for(int j=0;j<k;j++)d.push_back(U(d[j])*pp%MOD);}
   if(e)w=I(w)*(p-1)*c/(p*120);else w=I(w)*(p*120-c)/(p*120);
  }assert(rem==1);w/=n;if(!w)continue;
  int h105[105]={};for(U x:d)h105[x%105]++;
  vector<pair<int,int>>opts;int old=0;for(int i=0;i<48;i++){int sum=0;for(int x=0;x<105;x++)if(ok[i][x])sum+=h105[x];old=max(old,sum);opts.emplace_back(sum,i);}if(old<=8){if(argc>2)cout<<"n "<<n<<" "<<old<<" "<<old<<" "<<w<<"\n";continue;}
  sort(opts.rbegin(),opts.rend());int best=0;
  for(auto[base,i]:opts){
   if(base<=best)break;

   int C11[11]={},C13[13]={},joint[11][13]={},C17[17]={},C19[19]={},C23[23]={},C29[29]={};
   vector<uint32_t> el;el.reserve(base);
   for(U x:d)if(ok[i][x%105]){el.push_back(x);int a=x%11,b=x%13;C11[a]++;C13[b]++;joint[a][b]++;C17[x%17]++;C19[x%19]++;C23[x%23]++;C29[x%29]++;}
   assert(int(el.size())==base);
   int omit=base;int aa=1,bb=1;
   for(int a=1;a<11;a++)for(int b=1;b<13;b++){int z=C11[a]+C13[b]-joint[a][b];if(z<omit){omit=z;aa=a;bb=b;}}
   if(base-omit<=best)continue;
   // Exact three-prime union; if 17 has a missing unit class, min pair
   // already attains exact min triple by choosing that absent class.
   int m17=*min_element(C17+1,C17+17);
   if(m17){
    int j17a[11][17]={},j17b[13][17]={},tr[11][13][17]={};
    for(U x:el){int a=x%11,b=x%13,c=x%17;j17a[a][c]++;j17b[b][c]++;tr[a][b][c]++;}
    auto cost=[&](int a,int b,int c){return C11[a]+C13[b]-joint[a][b]+C17[c]-j17a[a][c]-j17b[b][c]+tr[a][b][c];};
    int tri=base;for(int c=1;c<17;c++)tri=min(tri,cost(aa,bb,c));
    for(int a=1;a<11;a++)for(int b=1;b<13;b++)if(C11[a]+C13[b]-joint[a][b]<tri)for(int c=1;c<17;c++)tri=min(tri,cost(a,b,c));
    assert(tri>=omit);omit=tri;
   }
   if(base-omit<=best)continue;
   // Extend with conditional unavoidable new rejected cells. For every
   // residue b at ell, subtract MAX pair overlap for each previously used
   // prime independently, then take MIN over b. Union bound on overlap
   // gives rigorous additional removal with all earlier shifts unknown.
   int ell[]={11,13,17,19,23,29};int*Cs[]={C11,C13,C17,C19,C23,C29};
   for(int e=3;e<6;e++){
    int p=ell[e];if(*min_element(Cs[e]+1,Cs[e]+p)==0)continue;
    int tmp[29]={};for(int b=1;b<p;b++)tmp[b]=Cs[e][b];
    for(int f=0;f<e;f++){
     int l=ell[f];int h[29][29]={};
     for(U x:el)h[x%l][x%p]++;
     for(int b=1;b<p;b++){int m=0;for(int a=1;a<l;a++)m=max(m,h[a][b]);tmp[b]-=m;}
    }
    int extra=max(0,*min_element(tmp+1,tmp+p));omit+=extra;
   }
   omit=max({omit,m17,*min_element(C19+1,C19+19),*min_element(C23+1,C23+23),*min_element(C29+1,C29+29)});
   assert(0<=omit&&omit<=base);best=max(best,base-omit);
  }
  assert(0<=best&&best<=old);if(argc>2)cout<<"n "<<n<<" "<<old<<" "<<best<<" "<<w<<"\n";if(best==old)continue;
  int b=6*((n%2==0)+(n%4==0)+(n%8==0))+2*((n%3==0)+(n%9==0))+(n%5==0);
  agg[{b,old,best}]+=w;cnt++;weighted+=w;saving+=I(w)*(old-best);
 }
 assert(saving<=UINT64_MAX);cout<<"stats "<<N<<" "<<v.size()<<" "<<cnt<<" "<<weighted<<" "<<U(saving)<<"\n";
 for(auto [z,w]:agg){auto [b,h,k]=z;cout<<"r "<<b<<" "<<h<<" "<<k<<" "<<w<<"\n";}
}
