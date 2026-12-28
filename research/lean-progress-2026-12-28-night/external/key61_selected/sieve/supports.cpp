#include "census.h"
#ifdef NDEBUG
#error asserts
#endif

constexpr U T=1000000000000000000ULL,cut=4800000000ULL;
constexpr int M=65536;
struct Rule{
 U hi,lo,w,u;
};
vector<Rule> pool;vector<int> psx;
U mass[N],need,first;I second;
int fee(int p){return p<=61?165:p<=127?150:p<=331?135:p<=631?150:185;}
U up(I a,U b){I x=(a+b-1)/b;assert(x<=UINT64_MAX);return x;}
void gen(int k,int j,U lo,U hi,U w,U u){
 if(k>=4){
  assert(lo<=hi&&w<=hi&&hi>=cut);
  pool.push_back({hi,lo,w,u});
  if(k==12)return;
 }
 for(int t=j;t<(int)psx.size();t++){
  U p=psx[t],v=hi;
  for(int r=0;r<max(1,4-k);r++)v=up(I(v)*185,100*(p-1));
  if(v<cut)break;
  U h=up(I(hi)*fee(p),100*(p-1));if(h<cut)continue;
  assert(u<UINT64_MAX/p);
  gen(k+1,t+1,I(lo)*fee(p)/(100*(p-1)),h,I(w)*fee(p)/(100*p),u*p);
 }
}
struct Tail{
 vector<U>a,b;
 Tail(vector<U> W){
   a=W;b=W;U u=0,v=0;
   for(int j=(int)W.size()-1;j>=0;j--){
    a[j]=u;b[j]=v;
    assert(I(v)+I(j)*W[j]<UINT64_MAX);
    u+=W[j];v+=W[j]*j;
   }
 }
 I F(U z,U h)const{
  U j=h/z;
  if(j>=a.size())return 0;
  return I(b[j])*z-I(a[j])*h;
 }
};
struct Trial{int k;U l;};
vector<Trial> trials;
void pnum(I v){if(v>=10)pnum(v/10);cout<<int(v%10);}
int main(int argc,char**argv){
 init();int mode=5;
 ifstream w(argv[1],ios::binary);
 U head[4];vector<U> t(M+1);
 w.read((char*)head,sizeof(head));w.read((char*)mass,sizeof(mass));w.read((char*)t.data(),t.size()*8);assert(w);
 need=head[0];second=(I(head[1])<<64)+head[2];first=head[3];
 Tail full(t);
 for(int p=31;p<=65536;p++){
  bool b=true;for(int j=2;j*j<=p;j++)if(p%j==0){b=false;break;}
  if(b)psx.push_back(p);
 }
 assert(I(T)*185*185*185*185<I(cut)*100000000*30*36*40*65536);
 gen(0,0,T,T,T,1);
 cout<<"listed "<<pool.size()<<endl;
 for(int i=0;i<4;i++){
  for(U j:{12,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,64,66,68,70,80,90,100,120,145,170,195,220,235,250,265,280,295,310,325,340,355,370,385,400,415,430,445,460,475,490}){
   trials.push_back({i,j*100000000000ULL});
  }
 }
 U sizes[]={0,20000,300000,10000000,150000000,100000000000ULL};
 vector<U> limits={0,24000000000ULL,60000000000ULL,130000000000ULL,370000000000ULL,1300000000000ULL};
 vector<Tail> tabs;vector<int>lens;
 for(U s:sizes){
  vector<U> v(M+1);int l=countTo(s);lens.push_back(l);
  for(int i=0;i<l;i++)v[H[i]]+=mass[i];
  tabs.emplace_back(v);
 }
 vector<vector<I>> sums(omp_get_max_threads(),vector<I>(trials.size(),0));
 I rem=second;
 for(auto v:pool){
   assert(rem>=I(v.lo)*v.lo);rem-=I(v.lo)*v.lo;
 }
 cout<<"rem ";pnum(rem);cout<<endl;
 #pragma omp parallel for schedule(dynamic,256)
 for(int m=0;m<(int)pool.size();m++){
   auto v=pool[m];auto&fees=sums[omp_get_thread_num()];
   int level=0;while(mode>level&&level+1<(int)limits.size()&&v.hi>=limits[level+1])level++;
   int len=lens[level];
   vector<U> hh(1);
   if(len){
    auto b=countv(v.u,len,2000,75);
    for(int i=0;i<len;i++){
     if(b[i]>=hh.size())hh.resize(1+b[i]);
     hh[b[i]]+=mass[i];
    }
   }
   Tail local(hh);
   for(int j=0;j<(int)trials.size();j++){
    auto tr=trials[j];U den=tr.k*v.hi+tr.l;
    I val=full.F(v.hi,den);
    if(len){
     I base=tabs[level].F(v.hi,den),real=local.F(v.hi,den);
     assert(base>=real&&val>=base);
     val-=((base-real)/v.hi)*v.w;
    }
    assert(fees[j]+val>=fees[j]); fees[j]+=val;
   }
 }
 for(int j=0;j<(int)trials.size();j++){
  auto tr=trials[j];I s=0;
  for(auto &a:sums){assert(s+a[j]>=s);s+=a[j];}
  U mx=0;
  for(int k=tr.l/cut;k<=M;k++){
   I f=full.F(1,k+tr.k)*(k+1);
   assert(f<=UINT64_MAX);mx=max(mx,U(f));
  }
  assert((rem/tr.l+1)<I(1)<<64);
  I tail=(rem/tr.l+1)*mx;
  assert(s+tail>=s);
  I all=s+tail+I(need)*first; assert(all>=s+tail);
  assert(I(all/T)+1<=UINT64_MAX);
  cout<<tr.k<<" "<<tr.l<<" ";
  pnum(s);cout<<" ";pnum(tail);cout<<" ";pnum(all);cout<<" "<<up((all/T)+1,1000)<<endl;
 }
}
