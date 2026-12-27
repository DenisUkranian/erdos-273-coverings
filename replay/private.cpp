#include<bits/stdc++.h>
#ifndef GM
#define GM 2520
#endif
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;
using I=long long;using Z=__int128_t;
constexpr int H=720,Q=907200;constexpr I S=1LL<<48,T=1000000000000LL;
struct Group{int m;I v;vector<int> a,b;};
struct Term{int m,r,sg;unsigned mask=0;};
vector<Group> gs;
map<int,vector<int>> basis;
vector<int> branch={28,42,70,72,96,100,108,112,126,150,162,180,192,210,240,270,280,336,378,400,420,432,540,576,600,630};
vector<int> ids,levels;
vector<Term> steps;
const set<int> core={4,6,10,12,16,18,30,36,40,60};
I floorloss,goal;map<int,I> frozen,fr7;
int cap,depth,nodes;constexpr int F=15;
constexpr int wa[F]={25,25,21,25,24,25,18,25,14,25,10,25,6,25,0},wb[F]={25,21,25,24,25,18,25,14,25,10,25,6,25,0,25};
Z need[F],fixedfee[F];long long edges;
bool prime(I x){if(x<2)return false;for(I p=2;p*p<=x;p++)if(x%p==0)return false;return true;}
map<int,I> periods[27];
void init(){
 vector<I>v={1};for(int p:{2,3,5,7})for(int i=0;i<v.size();i++)if(v[i]*p<=10000000000LL)v.push_back(v[i]*p);
 map<int,I> weights;
 I tail=35*T/8;
 for(I n:v){
  tail-=T/n;
  I m=2*n;
  if(n==1||core.count(m)||!prime(m+1))continue;
  int g=gcd(m,I(Q));if(g>GM){
    int d=gcd(int(g),H),L=H,j=0;
    for(int a:branch){L=lcm(L,a); int e=gcd(g,L); if(e>GM)break;d=e;j++;}
    assert(j<26);
    if(j>=4){
       I c=(T*d+m-1)/m;
       periods[j][d]+=c;weights[d]+=c;continue;
    }
   }
   if(g>GM){int d=gcd(m,I(H));frozen[d]+=(T*d+m-1)/m;int f=gcd(m,I(5040));fr7[f]+=(T*f+m-1)/m;continue;}
  weights[g]+=(T*g+m-1)/m;
 }
 assert((tail+1)/2==68392);
 floorloss=(tail+1)/2*Q;
 for(auto [m,w]:weights){assert(w>0&&w<2*T);gs.push_back({m,w,vector<int>(m),vector<int>(m)});}
 for(int g=1;g<=H;g++)if(H%g==0)basis[g].resize(g);
 int l=H;
 for(int m:branch){
  int i=0;while(i<gs.size()&&gs[i].m!=m)i++;
  assert(i<gs.size()&&gs[i].v>=T);
  ids.push_back(i);levels.push_back(gcd(m,l));l=lcm(l,m);assert(Q%l==0&&prime(m+1)&&!core.count(m)&&count(branch.begin(),branch.end(),m)==1);
 }
}
int inv(int a,int n){I x=1,y=0,t=n,b=a;while(t){I k=b/t;b-=k*t;swap(b,t);x-=k*y;swap(x,y);}assert(b==1);return x%n;}
Term cross(Term a,int m,int r){
 int g=gcd(a.m,m);
 if((r-a.r)%g)return {0,0,0};
 int k=m/g;I x=I((r-a.r)/g)*inv(a.m/g,k)%k;if(x<0)x+=k;
 return {a.m*k,a.r+int(a.m*x),-a.sg};
}

int discount[60],discount5[2][3][5];
vector<pair<int,int>> cuts;
Z needW;
int missing;
I successes=0;
map<int,vector<pair<int,int>>> profiles;
vector<tuple<int,int,int>> fee;
void loadW(const char *path){
 ifstream f(path);assert(f);int id,n,r,w;
 while(f>>id>>n){assert(0<=n&&n<=30&&!profiles.count(id));
  auto &v=profiles[id];
  for(int j=0;j<n;j++){f>>r>>w;assert(f);v.push_back({r,w});}
 }
 assert(f.eof());
}
void selectW(int id){
 cuts=profiles.at(id);

 fill_n(discount,60,0);
 for(auto [r,w]:cuts){assert(r>0&&r<60&&r%2&&w>0&&w<=25&&!discount[r]);discount[r]=w;}
 for(int i=0;i<30;i++)discount5[i%2][i%3][i%5]=25-discount[2*i+1];
 fee.clear();
 for(int r=1;r<12;r+=2){
   int cnt[26]={};for(int j=r;j<60;j+=12)cnt[discount[j]]++;
   int p=0;for(int j=1;j<=25;j++)if(cnt[j]>cnt[p]+(p==0))p=j;
   if(p)fee.emplace_back(12,r,p);
   for(int j=r;j<60;j+=12)if(discount[j]!=p)fee.emplace_back(60,j,discount[j]-p);
 }
 for(int i=0;i<60;i++){int s=0;for(auto [p,r,w]:fee)if(i%p==r)s+=w;assert(s==discount[i]);}
}
void alter(int start,int dir){
 vector<Term> more;
 for(int j=start;j<steps.size();j++) if(steps[j].r%2)for(auto [period,r,w]:fee){
    Term v=cross(steps[j],period,r);
    if(v.m){v.sg*=-w; more.push_back(v);missing+=v.sg*dir*(Q/v.m);}
 }

 for(auto&z:gs)if(z.v){
  for(auto t:more){
   int d=gcd(z.m,t.m),f=t.sg*dir*(Q/t.m/(z.m/d));
   for(int i=t.r%d;i<z.m;i+=d)z.b[i]+=f;
  }
  for(int j=start;j<steps.size();j++){
   auto t=steps[j];
   int d=gcd(z.m,t.m),f=t.sg*dir*(Q/t.m/(z.m/d));
   for(int i=t.r%d;i<z.m;i+=d)z.a[i]+=f;
  }
 }
}
int chosen[32];
vector<int> mask0;
I byq[F][22];int baseline;
long long calls=0;
#include "fresh.h"
#include "extra.h"
#include "keep.h"
vector<pair<int,int>> fixed10;
void canonical(int i,int k,int m,bool *ok){
 fill_n(ok,k,true);
 for(int p:{2,3,5,7})for(int d=p; (m/2)%d==0;d*=p){
  assert(d<631);
  int prev=d/p;
  for(int s=0;s<2;s++){
   bool used[631]={};
   for(auto [g,b]:fixed10)if((b%2)==s && (g/2)%d==0)used[(b/2)%d]=1;
   for(int j=0;j<i;j++)if(chosen[j]%2==s&&(branch[j]/2)%d==0)used[(chosen[j]/2)%d]=1;
   for(int a=0;a<prev;a++){
    bool free=false;
    for(int t=a;t<d;t+=prev)if(!used[t]){
     if(free){for(int r=2*t+s;r<k;r+=2*d)ok[r]=false;}
     free=true;
    }
   }
  }
 }
}
#ifdef CROSSCHECK
#include "wider.h"
#endif
namespace s6 {
constexpr int R=144,D=103680*25,P=15,M=160;
using CV=array<I,R>;
struct Unit{int k;I v;};
struct Group{int q,A,B;vector<vector<Unit>> T;I full=0,penalty;};
vector<Group> groups;
void init(const char*name){
 ifstream f(name);Group g;
 while(f>>g.q>>g.A>>g.B>>g.penalty){
  assert(groups.size()<9&&g.q==(array<int,9>{11,13,17,19,23,29,31,37,41})[groups.size()]&&g.penalty>=0&&g.penalty<(1LL<<40)&&g.A>=1&&g.A<=P&&g.B>=1&&g.B<=M);
  g.full=0;int n=g.A+g.B+g.A*g.B;g.T.clear();g.T.resize(n+2);
  for(int i=0;i<n+2;i++){
   for(int k=0;k<R;k++){I x;f>>x;assert(f&&x>=0&&x<(1LL<<40));g.full+=x*((i<g.A||i==n)?3:1);if(x)g.T[i].push_back({k,x});}
  }
  assert(g.full<(1LL<<40));groups.push_back(g);
 }assert(groups.size()==5);
}
using Line=array<int,6>;
using W=array<Line,R>;
using Six=array<I,6>;
struct Problem{
 int A,B;
 I side[P][2],best;
 Six C[P][M],T[M];
 void visit(int i,I L){
  I ub=L;for(int b=0;b<B;b++)ub+=*max_element(T[b].begin(),T[b].end());
  if(ub<=best)return;
  if(i==A){best=ub;return;}
  int preferred=side[i][1]<side[i][0];
  for(int z=0;z<2;z++){
   int p=preferred^z,r=1-p;
   for(int b=0;b<B;b++)for(int k=r;k<6;k+=2)T[b][k]-=C[i][b][k];
   visit(i+1,L-side[i][p]);
   for(int b=0;b<B;b++)for(int k=r;k<6;k+=2)T[b][k]+=C[i][b][k];
  }
 }
};
using Vec=array<int,R>;
inline I dot(const vector<Unit>&v,const Vec &w){
 I s=0;for(auto u:v)s+=u.v*w[u.k];return s;
}
inline Six dots(const vector<Unit>&v,const W&w){
 Six out{};
 for(auto u:v)for(int r=0;r<6;r++)out[r]+=u.v*w[u.k][r];
 return out;
}
void eval(const W&h,I*best){
 Vec p[2]={},m6{},m2{};
 for(int k=0;k<R;k++)for(int r=0;r<6;r++){
   p[r%2][k]+=h[k][r];
   m6[k]=max(m6[k],h[k][r]);m2[k]=max(m2[k],p[r%2][k]);
 }
 for(int j=0;j<groups.size();j++){
   auto &g=groups[j];int A=g.A,B=g.B,n=A+B+A*B;
   I val=(g.full-g.penalty)*D-dot(g.T[n],m2)-dot(g.T[n+1],m6),L=0;
   Problem obj;obj.A=A;obj.B=B;obj.best=0;
   for(int a=0;a<A;a++){
     I x=dot(g.T[a],p[0]),y=dot(g.T[a],p[1]),z=max(x,y);
     obj.side[a][0]=z-x;obj.side[a][1]=z-y;L+=z;
   }
   for(int b=0;b<B;b++){
     auto &t=obj.T[b];t=dots(g.T[A+b],h);
     for(int a=0;a<A;a++){
       auto &c=obj.C[a][b];c=dots(g.T[A+B+b*A+a],h);
       for(int r=0;r<6;r++)t[r]+=c[r];
     }
   }
   for(int p=0;p<2;p++){
      I value=L;
      for(int a=0;a<A;a++)value-=obj.side[a][p];
      for(int b=0;b<B;b++)value+=max({obj.T[b][p],obj.T[b][p+2],obj.T[b][p+4]});
      obj.best=max(obj.best,value);
   }
   obj.visit(0,L);
#ifdef VERIFY_PHASE
   I exhaustive=0;
   for(int mask=0;mask<(1<<A);mask++){
      I v=L;
      for(int a=0;a<A;a++)v-=obj.side[a][(mask>>a)&1];
      for(int b=0;b<B;b++){
         I winner=0;
         for(int r=0;r<6;r++){
           I z=obj.T[b][r];
           for(int a=0;a<A;a++)if(((mask>>a)&1)!=r%2)z-=obj.C[a][b][r];
           winner=max(winner,z);
         }
         v+=winner;
      }
      exhaustive=max(exhaustive,v);
   }
   assert(exhaustive==obj.best);
#endif

   best[j]=max(best[j],(val-obj.best)/(D/64));
 }
}
}

constexpr int NC=180, MAXV=300,RN=103680;
int nv;
using Vec=array<int,NC>;
using Cost=array<I,NC>;
Cost leftOver;
vector<Cost>book;
I grand;
struct Route{int i,j; Cost h;};
vector<Route>routes;
Cost later{};
void initdeep(){
 ifstream lr("long.tbl");
 for(auto &a:later){lr>>a;assert(lr&&a>=0);}
 assert(accumulate(later.begin(),later.end(),0LL)<(1LL<<36));
 ifstream f("deep.tbl");int len;f>>nv>>len;assert(len==NC&&nv>0&&nv<MAXV&&f);
 for(int k=0;k<NC;k++){I &x=leftOver[k];f>>x;x+=later[k];grand+=x;}
 assert(grand<(1LL<<39));
 ifstream sh("shift.tbl");int a,b;
 while(sh>>a>>b){
  Route r{};r.i=a;r.j=b;assert(a>=0&&a<b&&b<nv);
  for(I &v:r.h){sh>>v;assert(sh&&v>=0);}
  routes.push_back(r);
 }
 assert(routes.size()==200);
 book.resize(nv);for(auto &v:book)for(int k=0;k<NC;k++){f>>v[k];assert(f&&v[k]>=0);leftOver[k]-=v[k];assert(leftOver[k]>=0);}
}
using B6=array<int,6>;
struct Face{
 int low[144][3];
 Vec z[2];I paid[2][MAXV],moved[2][200];
};
B6 prefix(int v, const int *w){
 B6 ans{};int p=v&127,blocks=31&(v>>7),d=(v>>12)&31,e=(v>>17)&31;
 int h=6-__builtin_popcount(p);assert(h>=0);
 int z=(v>>22)-1;
 for(int j=0;j<2;j++){
  int ss=0,hi=0,mx=0;
  for(int i=0;i<5;i++)if(!(blocks>>i&1)){
   int t=5-(d<25&&d%5==i)-(e<25&&e%5==i&&e!=d);
   int b=j?1:h-(z>=0&&i==z%5&&!(p>>(z%7)&1));
   if(w)b*=w[i];assert(b>=0);hi=max(hi,t*b);ss+=t*b;mx=max(mx,b);
  }
  ans[3*j+2]=mx;ans[3*j+1]=hi-mx;ans[3*j]=ss-hi;
 }
 return ans;
}
template<int p,int n,int count> void row(B6 *arr,int b){
 B6 a[n],v{};
 for(int j=0;j<n;j++)a[j]=arr[j*b];
 int l=0;
 for(int mx=n;mx>=1;mx/=p){
  B6 r{};for(int j=0;j<mx;j++)for(int i=0;i<6;i++)r[i]=max(r[i],a[j][i]);
  for(int i=0;i<6;i++)arr[(count-1-l)*b][i]=r[i]-v[i];
  v=r;l++;
  if(mx>1)for(int j=mx/p;j<mx;j++)for(int i=0;i<6;i++)a[j%(mx/p)][i]+=a[j][i];
 }
 assert(l==count);
}
void face(Face &o,int side,int steps,bool weighted){
 assert(!weighted||side==1);
 B6 a[32*81],b[32*81];
 if(steps>13){
  // bit 0..6 is the allowed set of 7-digits at the given (i,j,k)
  unsigned char box[32*81][25];
  memset(box,127,sizeof box);
  auto clear=[&](int n,int r){
   if(r%2!=side)return;
   n/=2;r/=2;int x=gcd(n,32),y=gcd(n,81),z=gcd(n,25),d=gcd(n,7);
   assert(x*y*z*d==n);
   int v=d==7?(127^(1<<(r%7))):0;
   for(int j=r%y;j<81;j+=y)for(int i=r%x;i<32;i+=x)for(int k=r%z;k<25;k+=z)
      box[j*32+i][k]&=v;
  };
  for(auto [n,r]:fixed10)clear(n,r);
  for(int t=0;t<steps;t++)clear(branch[t],chosen[t]);
  for(int i=0;i<32*81;i++){
   B6 z{};
   for(int j=0;j<5;j++){
    int sum=0,mx=0,c=0;
    for(int l=j;l<25;l+=5){
     int h=__builtin_popcount(box[i][l]);
     if(h){sum+=h-1;c++;mx=max(mx,h-1);}
    }
    if(weighted){int w=discount5[i%2][(i/32)%3][j];sum*=w;mx*=w;c*=w;}
    z[0]+=sum;z[1]=max(z[1],sum);z[2]=max(z[2],mx);
    z[3]+=c;z[4]=max(z[4],c);z[5]=max(z[5],c?(weighted?discount5[i%2][(i/32)%3][j]:1):0);
   }
   z[0]-=z[1];z[1]-=z[2];z[3]-=z[4];z[4]-=z[5];a[i]=z;
  }
 }else{
 int mask[32*81];fill_n(mask,32*81,(29<<12)+(29<<17));
 auto apply=[&](int n,int r){
  if(r%2!=side)return;
  n/=2;r/=2;
  int a=gcd(n,32),b=gcd(n,81),c=gcd(n,25),d=gcd(n,7);
  assert(a*b*c*d==n);
  for(int j=r%b;j<81;j+=b)for(int i=r%a;i<32;i+=a){
    int &v=mask[j*32+i];if(v<0)continue;
    if(c==1&&d==1)v=-1;
    else if(c==1)v|=1<<(r%7);
    else if(c==5&&d==7){assert(n==35);v|=(1+r%35)<<22;}
    else if(c==5){assert(d==1);v|=128<<(r%5);}
    else {assert(d==1&&(n==50||n==75));int sh=n==50?12:17;v=(v&~(31<<sh))|((r%25)<<sh);}
  }
 };
 for(auto [n,r]:fixed10)apply(n,r);
 for(int t=0;t<steps;t++)apply(branch[t],chosen[t]);

 int cache[256];fill_n(cache,256,-2);B6 val[256];
 for(int i=0;i<32*81;i++){
  int v=mask[i];if(v<0){a[i]={};continue;}
  if(weighted){a[i]=prefix(v,discount5[i%2][(i/32)%3]);continue;}
  int k=unsigned(v)*2654435761u>>24;
  if(cache[k]!=v){cache[k]=v;val[k]=prefix(v,nullptr);}a[i]=val[k];
 }
 }

 {
   constexpr int order=1;
   copy_n(a,32*81,b);
   if(!order){
     for(int i=0;i<81;i++)row<2,32,6>(b+32*i,1);
     for(int l=0;l<3;l++)for(int i=0;i<6;i++)row<3,27,4>(b+l*32+i,96);
   }else{
     for(int l=0;l<3;l++)for(int i=0;i<32;i++)row<3,27,4>(b+l*32+i,96);
     for(int i=0;i<12;i++)row<2,32,6>(b+i*32,1);
   }
   for(int i=0;i<6;i++)for(int j=0;j<4;j++)for(int t=0;t<6;t++){
     int k=i+6*j+24*t;
     int den=array<int,6>{16,8,4,2,1,1}[i]*array<int,4>{18,6,2,1}[j]*array<int,6>{120,24,6,20,4,1}[t];
     for(int l=0;l<3;l++){
       int z=b[i+96*j+32*l][t];
       assert(0<=z&&z<=den*(weighted?25:1)&&RN%den==0);
       o.low[k][l]=z*(RN/den);
     }
   }
 }
 copy_n(a,32*81,b);
 for(int i=0;i<81;i++)row<2,32,6>(a+32*i,1);
 for(int i=0;i<6;i++)row<3,81,5>(a+i,32);
 for(int i=0;i<32;i++)row<3,81,5>(b+i,32);
 for(int i=0;i<5;i++)row<2,32,6>(b+32*i,1);
 for(int u=0;u<2;u++){
  Vec&z=o.z[u];
  for(int i=0;i<6;i++)for(int j=0;j<5;j++)for(int t=0;t<6;t++){
   int k=i+6*j+30*t,den=array<int,6>{16,8,4,2,1,1}[i]*array<int,5>{54,18,6,2,1}[j]*array<int,6>{120,24,6,20,4,1}[t];
   int r=(u?b:a)[i+32*j][t];assert(r>=0&&r<=den*(weighted?25:1)&&RN%den==0);z[k]=r*(RN/den);
  }
  for(int t=0;t<nv;t++)o.paid[u][t]=inner_product(z.begin(),z.end(),book[t].begin(),0LL);
  for(int t=0;t<(int)routes.size();t++)o.moved[u][t]=inner_product(z.begin(),z.end(),routes[t].h.begin(),0LL);
 }
}
struct Tag{
 array<unsigned short,26> rs{};
 bool operator==(const Tag&o)const{return rs==o.rs;}
};
struct Item{Tag t; Face f; bool ok=false;};
constexpr int Cache=4096;
Item cache[3][Cache];
const Face& getface(int i,int s){
 Tag t;unsigned h=0;
 for(int k=0;k<i;k++)if(chosen[k]%2==(s!=0)){
  t.rs[k]=chosen[k]+1;h=h*12347u+t.rs[k]+k*234103u;
 }
 auto &e=cache[s][(h*2654435761u)>>(32-12)];
 if(!e.ok||!(e.t==t)){e.ok=true;e.t=t;face(e.f,s!=0,i,s==2);}
 return e.f;
}
constexpr int NA=8,MaxAmp=1800;
constexpr int R2[NA]={2,3,4,6,10,18,34,66};
struct CoefA{I v;int id;};
struct Amp{Cost eq; int q;};
vector<CoefA> ar[NC][NA];
vector<Amp> primesA;
Cost fullAmp;I capA[NC][NA];
int nA;
void initamp(){
 I mass=0;
 for(auto name:{"amp11.tbl","amp43.tbl"}){
  ifstream f(name);
  int q,n;
  while(f>>q>>n){
   Amp ap{};ap.q=q;
   for(int i=0;i<NC;i++){f>>ap.eq[i];assert(f&&ap.eq[i]>=0);mass+=ap.eq[i];fullAmp[i]+=ap.eq[i];}
   primesA.push_back(ap);
   Cost sum[NA]={};
   for(int j=0;j<n;j++){
    Cost t[NA];int id=-1;
    for(int r=0;r<NA;r++){
     int d,z;f>>d>>z;assert(f&&z==R2[r]&&(id<0||id==d));id=d;
     for(int k=0;k<NC;k++){
      f>>t[r][k];assert(f&&t[r][k]>=0);
      sum[r][k]+=t[r][k];assert(sum[r][k]<=ap.eq[k]);
     }
    }
    if(accumulate(t[0].begin(),t[0].end(),0LL)<(1LL<<25))continue;
    assert(nA<MaxAmp);
    for(int r=0;r<NA;r++)for(int k=0;k<NC;k++)if(t[r][k]){ar[k][r].push_back({t[r][k],nA});capA[k][r]+=t[r][k];}
    nA++;
   }
  }
 }
 assert(primesA.size()==21&&mass<(1LL<<39));
 for(int k=0;k<NC;k++){
  I total=leftOver[k];
  for(auto&u:book)total+=u[k];
  assert(total>=fullAmp[k]);
  fullAmp[k]=total;
 }
}
I amptest(const Vec &x,const Vec &y,int u,bool w=false){
 I H[MaxAmp];
 fill_n(H,nA,0LL);
 I base=0,orig=0;
 for(int k=0;k<NC;k++){
  I a=x[k]*wa[u],b=y[k]*(w?1:wb[u]),d=a-b;
  base+=(RN*25-max(a,b))*fullAmp[k];
  if(!d)continue;
  I D=abs(d),m=max(a,b);
  int r=0;
  while(r+1<NA&&R2[r+1]*D<=2*m)r++;
  I hi=r==NA-1?0:(2*m-R2[r]*D)/(R2[r+1]-R2[r]);
  orig+=capA[k][r]*(D-hi);
  if(hi)orig+=capA[k][r+1]*hi;
  if(d<0)hi=-hi;
  for(const auto&e:ar[k][r])H[e.id]+=e.v*(d-hi);
  if(hi)for(const auto&e:ar[k][r+1])H[e.id]+=e.v*hi;
 }
 for(int j=0;j<nA;j++)orig-=abs(H[j]);
 assert(orig>=0&&orig%2==0);
 return base+orig/2;
}


#include "groups.h"
namespace rb {
constexpr int D=103680*25;
struct Link{int k; I a,b;};
struct Pool{
 I p[180],full[180];
 vector<Link> edges;
 vector<int> end;
};
vector<Pool> book;
void init(const char*certificate,const char*source){
 ifstream src(source),in(certificate);int tag,q,n;
 while(in>>tag>>q>>n){
   int ref,c;src>>ref>>c;assert(src&&ref==q&&models.at(book.size()).q==q&&n>0);
   Pool p;I sum=0,sumP=0;
   for(I &x:p.full){src>>x;assert(src&&x>=0);sum+=x;}
   for(I &x:p.p){in>>x;assert(in&&x>=0);x=(x+63)/64;sumP+=x;}
   assert(sum<(1LL<<39)&&sumP<(1LL<<39));I u=0,v=0;
   for(int i=0;i<n;i++){
     int len;in>>len;assert(in&&len>0);
     for(int j=0;j<len;j++){
       int k;I a,b;in>>k>>a>>b;assert(in&&k>=0&&k<180&&a>=0&&b>=0);
       a/=64;b/=64;u+=a;v+=b;
       if(a||b)p.edges.push_back({k,a,b});
     }
     p.end.push_back(p.edges.size());
   }
   assert(u<=sumP&&v<=sumP);book.push_back(move(p));
 }
 assert(!book.empty()&&book.size()<=21);
}
template<class X>void improve(const X&xx,const X&yy,int ca,int cb,I*best){
 int x[180],y[180];
 for(int k=0;k<180;k++){x[k]=ca*xx[k];y[k]=cb*yy[k];assert(0<=x[k]&&x[k]<=D&&0<=y[k]&&y[k]<=D);}
 for(int j=0;j<int(book.size());j++){
   auto &p=book[j];I base=0,corr=0;
   for(int k=0;k<180;k++){
     base+=I(D-max(x[k],y[k]))*p.full[k];
     corr-=I(min(x[k],y[k]))*p.p[k];
   }
   int i=0;
   for(int end:p.end){
     I a=0,b=0;
     for(;i<end;i++){
      auto&e=p.edges[i];a+=e.a*x[e.k];b+=e.b*y[e.k];
     }
     corr+=min(a,b);
   }
   best[j]=max(best[j],(base+max(corr,0LL))/(D/64));
 }
}
}

namespace rb2 {
constexpr int D=103680*25;
struct Link{int k; I a,b;};
struct Pool{
 I p[180],full[180];
 vector<Link> edges;
 vector<int> end;
};
vector<Pool> book;
void init(const char*certificate,const char*source){
 ifstream src(source),in(certificate);int tag,q,n;
 while(in>>tag>>q>>n){
   int ref,c;src>>ref>>c;assert(src&&ref==q&&models.at(book.size()).q==q&&n>0);
   Pool p;I sum=0,sumP=0;
   for(I &x:p.full){src>>x;assert(src&&x>=0);sum+=x;}
   for(I &x:p.p){in>>x;assert(in&&x>=0);x=(x+63)/64;sumP+=x;}
   assert(sum<(1LL<<39)&&sumP<(1LL<<39));I u=0,v=0;
   for(int i=0;i<n;i++){
     int len;in>>len;assert(in&&len>0);
     for(int j=0;j<len;j++){
       int k;I a,b;in>>k>>a>>b;assert(in&&k>=0&&k<180&&a>=0&&b>=0);
       a/=64;b/=64;u+=a;v+=b;
       if(a||b)p.edges.push_back({k,a,b});
     }
     p.end.push_back(p.edges.size());
   }
   assert(u<=sumP&&v<=sumP);book.push_back(move(p));
 }
 assert(!book.empty()&&book.size()<=21);
}
template<class X>void improve(const X&xx,const X&yy,int ca,int cb,I*best){
 int x[180],y[180];
 for(int k=0;k<180;k++){x[k]=ca*xx[k];y[k]=cb*yy[k];assert(0<=x[k]&&x[k]<=D&&0<=y[k]&&y[k]<=D);}
 for(int j=0;j<int(book.size());j++){
   auto &p=book[j];I base=0,corr=0;
   for(int k=0;k<180;k++){
     base+=I(D-max(x[k],y[k]))*p.full[k];
     corr-=I(min(x[k],y[k]))*p.p[k];
   }
   int i=0;
   for(int end:p.end){
     I a=0,b=0;
     for(;i<end;i++){
      auto&e=p.edges[i];a+=e.a*x[e.k];b+=e.b*y[e.k];
     }
     corr+=min(a,b);
   }
   best[j]=max(best[j],(base+max(corr,0LL))/(D/64));
 }
}
}

I creditW[22];
struct Carry{
 I old[F][22],oldW[22];
 Carry(){memcpy(old,byq,sizeof old);memcpy(oldW,creditW,sizeof oldW);}
 ~Carry(){memcpy(byq,old,sizeof old);memcpy(creditW,oldW,sizeof oldW);}
};
bool perprime(int i,Z*lo,Z&special){
 const Face &x=getface(i,0);
 for(int u:{0,-1,1,2,3,4,5,6,7,8}){
  bool w=u<0;
  Z &lower=w?special:lo[u], &want=w?needW:need[u];
  if(!w&&i!=depth&&lower<-Z(25)*Q*T/135)continue;
  int left=w?25:wa[u], right=w?1:wb[u];
  const Face &y=getface(i,w?2:1);
  I *best=w?creditW:byq[u];
  if(w)for(int j=0;j<22;j++)best[j]=max(best[j],byq[0][j]);
  I sums[6]={};
  for(int a=0;a<2;++a)for(int b=0;b<2;++b){
   if(a==1&&x.z[0]==x.z[1])continue;
   if(b==1&&y.z[0]==y.z[1])continue;
   Cost top;
   for(int k=0;k<NC;++k)top[k]=max(x.z[a][k]*left,y.z[b][k]*right);
   I diff[MAXV],gain[22]={};
   for(int j=0;j<nv;++j)diff[j]=x.paid[a][j]*left-y.paid[b][j]*right;
   if(u<5){
    int t=-1;
    for(auto&r:routes){
     ++t;
     I &p=diff[r.i], &q=diff[r.j];
     if(p>0&&q<0){
      I f=min({p,-q,x.moved[a][t]*left});
      p-=f;q+=f;gain[owner[r.i]]+=f;
     }else if(p<0&&q>0){
      I f=min({-p,q,y.moved[b][t]*right});
      p+=f;q-=f;gain[owner[r.i]]+=f;
     }
    }
   }
   for(int j=0;j<21;j++){
    auto &v=pp[j];I val=inner_product(top.begin(),top.end(),v.rest.begin(),0LL);
    for(int t=v.first;t<v.last;++t)val+=max(x.paid[a][t]*left,y.paid[b][t]*right);
    I score=v.top*RN*25-val+gain[j];assert(score>=0&&score<=v.top*RN*25);
    best[j]=max(best[j],score/(25*(RN/64)));
   }
   for(int t=0;t<6;t++){
    I score=0;
    for(int k=t*30;k<t*30+30;++k)score+=pp[21].rest[k]*(RN*25-top[k]);
    sums[t]=max(sums[t],score);
   }
  }
  best[21]=max(best[21],accumulate(sums,sums+6,0LL)/(25*(RN/64)));

  if(i>=5&&(u<=0||u==3)&&(i==26||lower>-Z(25)*Q*T/(w?70:250))){
    {
      s6::W h;
      for(int k=0;k<144;k++)for(int l=0;l<3;l++){
         h[k][2*l]=x.low[k][l]*left;
         h[k][2*l+1]=y.low[k][l]*right;
      }
      I pre=accumulate(best,best+22,0LL);
      s6::eval(h,best);
      I subtotal=accumulate(best,best+22,0LL);
      Z candidate=25*(Z(Q)*(T/1000000)*baseline-Z(subtotal)*T*Q/S+floorloss);
      if(candidate<=want+lower)return true;
#ifdef REPORT
      if(w)cerr<<"gap "<<i<<" "<<(double)(candidate-want-lower)/(25*Q*1e6)<<" gain "<<(subtotal-pre)*1e6/S<<endl;
#endif
    }
  }
  if(i==26&&w){
   for(int a=0;a<2;a++)for(int b=0;b<2;b++){
    rb::improve(x.z[a],y.z[b],left,right,best);
    rb2::improve(x.z[a],y.z[b],left,right,best);
   }
  }
  I charge=accumulate(best,best+22,0LL);
  auto improve=[&](I c){
   assert(c>=0&&c<S);
   Z ub=25*(Z(Q)*(T/1000000)*baseline-Z(c)*T*Q/S+floorloss);
   if(ub<want){lower+=want-ub;want=ub;}
   return lower>=0;
  };
  if(improve(charge))return true;
  if(u<=0&&lower>-Z(25)*Q*T/800){
   for(int a=0;a<2;a++)for(int b=0;b<2;b++){
    if(a==1&&x.z[0]==x.z[1])continue;
    if(b==1&&y.z[0]==y.z[1])continue;
    if(improve(amptest(x.z[a],y.z[b],0,w)/(25*(RN/64))))return true;
   }
  }
 }
 return false;
}

struct Fees{
 Z before[F];
 bool active;
 Fees(int i):active(i==4){
  if(!active)return;
  copy_n(fixedfee,F,before);
  fill_n(fixedfee,F,0);
  int a[5040];
  for(int t=0;t<5040;t++)a[t]=mask0[t%720];
  for(int j=0;j<4;j++)for(int t=chosen[j];t<5040;t+=branch[j])a[t]=0;
  for(auto [d,v]:fr7){
    int b[2]={};
    for(int r=0;r<d;r++){
      int h=0;for(int t=r;t<5040;t+=d)h+=a[t];
      b[r%2]=max(b[r%2],h*(Q/5040));
    }
    for(int u=0;u<F;u++)fixedfee[u]+=Z(v)*max(wa[u]*b[0],wb[u]*b[1]);
  }
 }
 ~Fees(){if(active)copy_n(before,F,fixedfee);}
};
struct Last{
 int i; Z before[F];
 Last(int v):i(v){
  if(periods[i].empty())return;
  copy_n(fixedfee,F,before);
  for(auto&g:gs)if(auto it=periods[i].find(g.m);it!=periods[i].end()){
   auto c=it->second;
   assert(g.v>=c);g.v-=c;
   int h[2]={};
   for(int j=0;j<g.m;j++)h[j%2]=max(h[j%2],g.a[j]);
   for(int j=0;j<F;j++)fixedfee[j]+=Z(c)*max(h[0]*wa[j],h[1]*wb[j]);
  }
 }
 ~Last(){
   if(periods[i].empty())return;
   copy_n(before,F,fixedfee);
   for(auto&g:gs)if(auto it=periods[i].find(g.m);it!=periods[i].end())g.v+=it->second;
 }
};


long long pruned=0;int forced[26], prefixLength; bool dfs(int i,int live,int L0){
 Fees fee(i);Last end(i);

 if(++nodes>cap)return false;
 #ifdef DIAG
 if(nodes%1000==0){cerr<<"trace "<<nodes<<" "<<i<<" ";for(int j=0;j<min(12,i);j++)cerr<<chosen[j]<<" ";cerr<<double(clock())/CLOCKS_PER_SEC<<endl;}
 #endif


 struct RestoreW{Z u=needW;~RestoreW(){needW=u;}} saveW;
 int gap[F]={},gapW=0;
 Z special=Z(live*25-missing)*T-needW-fixedfee[0];
 Z lo[F];for(int u=0;u<F;u++)lo[u]=Z(L0*wa[u]+(live-L0)*wb[u])*T-need[u]-fixedfee[u];
 for(auto &g:gs)if(g.v){
  int z[2]={},second[2]={};int paid=0,secondW=0;
  for(int j=0;j<g.m;j+=2){z[0]=max(z[0],g.a[j]);z[1]=max(z[1],g.a[j+1]);paid=max(paid,25*g.a[j+1]-g.b[j+1]);}
  special-=Z(g.v)*max(25*z[0],paid);
  if(g.v>T){
   bool found[3]={};
   for(int j=0;j<g.m;j+=2){
    for(int t=0;t<2;t++){
     int v=g.a[j+t];
     if(v==z[t]&&!found[t])found[t]=true;
     else second[t]=max(second[t],v);
    }
    int v=25*g.a[j+1]-g.b[j+1];
    if(v==paid&&!found[2])found[2]=true;
    else secondW=max(secondW,v);
   }
   int d=max(25*z[0],paid)-max({min(25*z[0],paid),25*second[0],secondW});
   special+=Z(g.v-T)*d;
   if(i<depth&&g.m==branch[i])gapW=d;
  }
  #ifdef CROSSCHECK
  int left=0,right=0,chk=0;
  for(int j=0;j<g.m;j+=2){
   assert(0<=g.a[j]&&g.a[j]<=Q/g.m&&0<=g.a[j+1]&&g.a[j+1]<=Q/g.m);
   left+=g.a[j];right+=g.a[j+1];chk+=g.b[j+1];assert(g.b[j]==0&&0<=g.b[j+1]&&g.b[j+1]<=25*g.a[j+1]);
  }
  assert(chk==missing&&left==L0 && left+right==live);
  #endif
  for(int u=0;u<F;u++){
    int a=z[0]*wa[u],b=z[1]*wb[u],top=max(a,b);
    lo[u]-=Z(g.v)*top;
    if(g.v>T){
     int d=top-max({min(a,b),wa[u]*second[0],wb[u]*second[1]});
     if(i<depth&&g.m==branch[i])gap[u]=d;
     lo[u]+=Z(g.v-T)*d;
    }
  }
 }
 if(*max_element(lo,lo+F)>=0)return true;
 if(special>=0){successes++;return true;}
 BackAll back; Carry carry;
 if(i==3||i==4){
 refine2(i,lo);if(*max_element(lo,lo+F)>=0)return true;
 }
 if((i==5||i==7||i==9||i==11||i==13||i==16||i==18||i==20||i==22||i==24||i==26)&&*max_element(lo,lo+F)>-Z(25)*Q*T/40){
 if(perprime(i,lo,special))return true;
 }
 if(i==depth){
 #ifdef DIAG
 cerr<<"unresolved "<<i<<" residues";for(int j=0;j<i;j++)cerr<<" "<<chosen[j];cerr<<endl;
 for(int j=0;j<5;j++)cerr<<wa[j]<<" "<<wb[j]<<" "<<I((-lo[j])*1000000000/(Z(25)*Q*T))<<endl;
 cerr<<"W "<<I((-special)*1000000000/(Z(25)*Q*T))<<endl;
 #endif
 return false;
 }
 Group&g=gs[ids[i]];
 int m=g.m,k=g.m;
 vector<pair<int,int>> opts;
 int z[2]={};
 for(int r=0;r<k;r++)z[r%2]=max(z[r%2],g.a[r]);
 int pk=max(z[0],z[1]);int high=0;
 for(int j=0;j<g.m;j++)high=max(high,25*g.a[j]-g.b[j]);
 bool allow[631];canonical(i,k,m,allow);
 #ifdef CROSSCHECK
 check_orbits(i,m,allow);
 #endif
 for(int r=0;r<k;r++)if(i<prefixLength?(forced[i]<0||r==forced[i]):allow[r]){
  int diffW=high-25*g.a[r]+g.b[r];
  bool good=special+Z(T)*diffW-Z(g.v-T)*(diffW?gapW:0)<0;
  for(int u=0;u<F;u++){
   int peak=max(wa[u]*z[0],wb[u]*z[1]);
   int diff=peak-(r%2?wb[u]:wa[u])*g.a[r];
   if(lo[u]+Z(T)*diff-Z(g.v-T)*(diff?gap[u]:0)>=0)good=false;
  }
  if(good)opts.emplace_back(-g.a[r],r);
 }
 if(!opts.size())return true;
 sort(opts.begin(),opts.end());assert(opts.size());
 g.v-=T;
 bool ok=true;
 for(auto [neg,r]:opts){
  chosen[i]=r;edges++;
  int start=steps.size();
  for(int j=0;j<start;j++){
    Term t=cross(steps[j],m,r);
    if(t.m){
        t.mask=steps[j].mask|(1u<<i);
        steps.push_back(t);
    }
  }
  long long witnesses[26]={};
  for(auto& t:steps) {
    assert(t.m>0 && Q%t.m==0);
    for(unsigned z=t.mask;z;z&=z-1)witnesses[__builtin_ctz(z)]-=t.sg*(Q/t.m);
  }
  bool redundant=false;
  for(int j=0;j<=i;j++){
    assert(0<=witnesses[j]&&witnesses[j]<=Q/branch[j]);
    if(!witnesses[j])redundant=true;
  }
  assert(witnesses[i]==-neg);
  if(redundant){
    // Check the reason for every rejection directly on the common period.
    int lost=0;
    while(lost<=i && witnesses[lost]>0) ++lost;
    assert(lost<=i);
    for(int x=chosen[lost];x<Q;x+=branch[lost]){
     if(!mask0[x%H])continue;
     bool covered=false;
     for(int j=0;j<=i;j++)if(j!=lost && x%branch[j]==chosen[j]){covered=true;break;}
     assert(covered);
    }
    pruned++;edges--;steps.resize(start);
    continue;
  }
  alter(start,1);ok=dfs(i+1,live+neg,L0+(r%2?0:neg));alter(start,-1);steps.resize(start);
  if(ok&&i<4){cerr<<"complete "<<i+1<<" path ";for(int q=0;q<=i;q++)cerr<<chosen[q]<<" ";cerr<<nodes<<endl;}
  if(!ok||!pk)break;
 }
 g.v+=T;return ok;
}
map<int,array<I,5>> fixed0;
void read0(){
 ifstream f("credits");
 int id; while(f>>id){
  assert(!fixed0.count(id));
  for(I& x:fixed0[id]){f>>x;assert(f&&x>=0&&x<S);}
 }
 assert(fixed0.size()==3646);
}
int main(int argc,char**argv){
 assert(argc==5);loadW(argv[4]);
 load();read0();readstrong();initdeep();initamp();separate();assert(getenv("PAIR_TABLE"));s6::init(getenv("PAIR_TABLE"));
   assert(getenv("FLOW_CERT")&&getenv("FLOW_SECOND"));
   rb::init(getenv("FLOW_CERT"),"separate.tbl");
   rb2::init(getenv("FLOW_SECOND"),"separate.tbl");init();loadextra();cap=atoi(argv[1]);depth=atoi(argv[2]);assert(depth<=branch.size());
 vector<vector<int>> cases;int flag;string p;
 ifstream f("../K/inst");while(f>>flag>>p){vector<int>x(10);for(auto&v:x)f>>v;cases.push_back(x);}
 int id;I cs[F];int done=0;I vn=0,ve=0;
 while(cin>>id){
 cin>>prefixLength;assert(cin&&0<=prefixLength&&prefixLength<=26);
 for(int k=0;k<prefixLength;k++){cin>>forced[k];assert(cin&&-1<=forced[k]&&forced[k]<branch[k]);}
 assert(0<=id&&id<(int)cases.size());
  mask0.clear();for(auto&a:cache)for(auto &e:a)e.ok=false;
  memset(byq,0,sizeof byq);
  vector<int> a(H,1);int j=0;
  fixed10.clear();steps={{1,0,1}};
  for(int m:core){
   int r=cases[id][j++];fixed10.emplace_back(m,r);for(int k=r;k<H;k+=m)a[k]=0;
   int u=steps.size();for(int t=0;t<u;t++){Term h=cross(steps[t],m,r);if(h.m)steps.push_back(h);}
  }
  int live=accumulate(a.begin(),a.end(),0)*(Q/H);
  for(auto&[d,b]:basis){fill(b.begin(),b.end(),0);for(int k=0;k<H;k++)b[k%d]+=a[k];}
  for(auto&g:gs){
   int d=gcd(g.m,H);auto&b=basis.at(d);
   for(int r=0;r<g.m;r++)g.a[r]=b[r%d]*(Q/lcm(g.m,H));
  }
  array<int,720> mask;
  copy(a.begin(),a.end(),mask.begin());improve(mask);extra(mask);
  for(int j=0;j<5;j++)for(int u=0;u<F;u++)byq[u][j]=max(byq[u][j],fixed0.at(id)[j]);
  for(int u=0;u<F;u++){cs[u]=0;for(auto c:byq[u])cs[u]+=c;}
  mask0=a;int cost=atoi(argv[3]);assert(cost>=110000&&cost<=165000);
  baseline=cost;for(I&c:cs)c=max(c,cs[0]);
  for(int j=0;j<F;j++)need[j]=25*(Z(Q)*(T/1000000)*cost-Z(cs[j])*T*Q/S+floorloss);
  fill_n(fixedfee,F,0);for(auto [d,v]:frozen){
   assert(H%d==0 && d%2==0);
   int h[2]={};
   for(int r=0;r<d;r++)h[r%2]=max(h[r%2],basis.at(d)[r]*(Q/H));
   for(int u=0;u<F;u++)fixedfee[u]+=Z(v)*max(wa[u]*h[0],wb[u]*h[1]);
  }
  selectW(id);
  needW=need[0];copy_n(byq[0],22,creditW);
  missing=0;for(int t=0;t<H;t++)missing+=discount[t%60]*a[t]*(Q/H);
  for(auto&g:gs){
    int d=gcd(g.m,H);vector<int> b(d);
    for(int t=0;t<H;t++)b[t%d]+=discount[t%60]*a[t];
    for(int r=0;r<g.m;r++)g.b[r]=b[r%d]*(Q/lcm(g.m,H));
  }
  int le=0;for(int r=0;r<H;r+=2)le+=a[r];
  nodes=0;edges=0;pruned=0;
  bool ok=dfs(0,live,le*(Q/H)); 

  cout<<id<<" "<<prefixLength<<" "<<ok<<" "<<nodes<<" "<<edges<<" "<<cs[0]<<" "<<cs[1]<<" "<<pruned<<endl;
  done+=ok;vn+=nodes;ve+=edges;
 }
 cerr<<"weighted "<<successes<<endl;
 cerr<<done<<" "<<vn<<" "<<ve<<" "<<calls<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
 return 0;
}



