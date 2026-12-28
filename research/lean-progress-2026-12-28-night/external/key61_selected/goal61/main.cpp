#include "census.h"
#ifdef NDEBUG
#error assertions required
#endif
using S=int64_t;using Z=__int128_t;
const U W=10000000000000000ULL,OUT=100000000000000ULL;
const int L=19;
U ceildiv(I a,I b){assert(a/b<UINT64_MAX);return U(a/b)+(a%b!=0);}
struct Law{U x[L+1]={};};
Law nxt(Law a,int p,int c,bool nonzero){
 Law v{};
 for(int i=0;i<=L;i++)if(a.x[i]){
  if(!nonzero)v.x[i]+=ceildiv(I(a.x[i])*(100*p-c),100*p);
  I top=I(a.x[i])*c*(p-1);I den=I(100)*p;
  for(int j=1;i+j<=L;j++){
   if(den<=top)den*=p;
   v.x[i+j]+=ceildiv(top,den);
  }
 }
 return v;
}
// weights per k = upper probability of seeing the selected first power divided by k
struct Tail {
 U A[L+2]={},B[L+2]={},C[L+2]={};
 Tail(const Law& z){
  for(int i=L;i>=1;i--){
   U e=ceildiv(z.x[i],i);
   A[i]=A[i+1]+e;B[i]=B[i+1]+i*e;C[i]=C[i+1]+(i*(i-1)/2)*e;
   assert(C[i]<38*W&&B[i]<4*W);
  }
 }
 inline I sum(S x,S y,S h) const{
   int i=1;
   if(x+y<=0){
    if(!h){if(!y||x+y*L<=0)return 0;i=1+(-x)/y;}
    else{
     for(i=2;i<=L;i++)if(x+y*i+h*(i*(i-1)/2)>0)break;
     if(i>L)return 0;
    }
   }
   Z v=Z(x)*A[i]+Z(y)*B[i]+Z(h)*C[i];
   assert(v>=0);
   return I(v);
 }
};
struct Config{
 int c,shift;
 vector<Law> sub;
 Law all,high;
 U tail;
};
int setting(int p,int mode){
 if(mode==0)return p<=61?165:p<=127?150:p<=331?135:p<=631?150:185;
 if(mode==1)return p<=251?215:190;
 if(mode==2)return p<=251?195:165;
 if(mode==3)return p<=127?170:145;
 if(mode==4)return p<=113?155:125;
 return mode;
}
Config laws(int u,int mode,int shift){
 Config z;z.c=setting(pr[u],mode);z.shift=shift;
 z.all={};z.all.x[0]=W;I moment=W;
 vector<Law> v;
 for(int j=0;j<u;j++){
  int p=pr[j],c=setting(p,mode);
  for(auto &y:v)y=nxt(y,p,c,false);
  v.push_back(nxt(z.all,p,c,true));
  z.all=nxt(z.all,p,c,false);
  // E[4^K] to bound the contribution of K>L at 2^K
  moment+=(moment*c*3+100*(p-4)-1)/(100*(p-4));
 }
 z.tail=ceildiv(moment*211,1ULL<<40);
 z.sub=v;z.high={};
 // compute expected number of high exponents directly by recurrence
 Law u0{},ex{};u0.x[0]=W;
 for(int j=0;j<u;j++){
  int p=pr[j],c=setting(p,mode);
  Law fee=nxt(ex,p,c,false);
  for(int i=0;i<=L;i++)if(u0.x[i]){
   I top=I(u0.x[i])*c*(p-1),den=I(100)*p;
   for(int k=1;i+k<=L;k++){
    if(den<=top)den*=p;
    fee.x[i+k]+=(k-1)*ceildiv(top,den);
   }
  }
  ex=fee;u0=nxt(u0,p,c,false);
 }
 z.high=ex;return z;
}
const int J=11;
struct Cut{
 U A[J+2]={},B[J+2]={},C[J+2]={};
 Cut(int i,int j,int u,int mode){
  U law[J+1]={W};
  for(int l=0;l<u;l++){
   int q=pr[l],c=setting(q,mode);
   bool one=l==i||l==j; U prob[4]={};
   if(!one)prob[0]=I(W)*(100*q-c)/(100*q);
   for(int a=1;a<=(one?1:3);a++){
    I den=100*q;for(int t=0;t<a;t++)den*=q;
    prob[a]=I(W)*c*(q-1)/den;
   }
   for(int k=J;k>=0;k--){
    I t=0;for(int d=0;d<=min(3,k);d++)t+=I(law[k-d])*prob[d];
    law[k]=t/W;
   }
  }
  for(int k=J;k>=2;k--){
   U e=law[k]/(k*(k-1));
   A[k]=A[k+1]+e;B[k]=B[k+1]+k*e;C[k]=C[k+1]+k*(k-1)/2*e;
  }
 }
 inline I sum(S x,S y,S h)const{
  int i=2; for(;i<=J;i++)if(x+i*y+h*(i*(i-1)/2)>0)break;
  Z v=Z(x)*A[i]+Z(y)*B[i]+Z(h)*C[i]; assert(v>=0);return I(v);
 }
};
int main(int argc,char**argv){
 init();
 int pos=atoi(argv[1]),limit=atoi(argv[2]),mode=atoi(argv[3]),maxpr=atoi(argv[4]),lim=atoi(argv[5]),full=atoi(argv[6]);
 assert(limit<=1531&&pos>=31);
 int nt=omp_get_max_threads();
 vector<vector<U>> total(nt,vector<U>(N));
 vector<U> moments(1532);
 #pragma omp parallel for schedule(dynamic,1)
 for(int u=int(pr.size())-1;u>=0;u--){
   int q=pr[u];if(q<pos||q>limit)continue;
   auto z=laws(u,mode,0);
   S c=z.c;assert(c>=110&&c<=300);
   auto main1=countv(q,N,5000000,155),main2=countv(q*q,N,300000,120);
   vector<S> cost(N);vector<I> val(N);
   S den=100LL*q*q*(q-1);
   Tail higher(z.high);
   for(int i=0;i<N;i++){
    S x=c*(q*(q-1LL)*main1[i]+(q-1LL)*main2[i]+H[i])-(c-100)*q*q*(q-1);
    S y=c*q*q*H[i];
    cost[i]=x;
    val[i]=I(z.all.x[0])*max(0LL,(long long)x)+higher.sum(x,y,y)+I(y)*z.tail;
   }
   int len=countTo(lim);vector<vector<S>> saved(u,vector<S>(len));
   for(int j=0;j<u;j++){
    int p=pr[j];
    auto a=countv(U(q)*p,N,120000,97);
    auto b=countv(U(q)*p*q,countTo(100000),30000,42);
    Tail f(z.sub[j]);
    for(int i=0;i<N;i++){
     S y=c*(q*(q-1LL)*a[i]+(i<int(b.size())?(q-1LL)*b[i]+H[i]:q*H[i]));
     val[i]+=f.sum(cost[i],y,c*q*q*H[i]);if(i<len)saved[j][i]=y;
     }
     for(int r=0;r<j&&p*pr[r]<=maxpr;r++){
      Cut g(j,r,u,mode);
      auto a3=countv(U(q)*p*pr[r],len,full,45);
      for(int i=0;i<len;i++){
       if(a3[i]>=H[i])continue;
       S x=cost[i],w=c*q*q*H[i],h=c*q*((q-1LL)*a3[i]+H[i]);
       S b1=saved[r][i],b2=saved[j][i];
       I loss=g.sum(x,b1,w)-g.sum(x,b1,h)+g.sum(x,b2,w)-g.sum(x,b2,h);
       assert(val[i]>=loss);val[i]-=loss;
      }
    }
   }
   auto&out=total[omp_get_thread_num()];
   I sum=0;
   for(int i=0;i<N;i++){
    U u=ceildiv(val[i],den*(W/OUT));
    assert(out[i]+u>=u);out[i]+=u;sum+=u/X[i];
   }
   assert(sum<=UINT64_MAX);
   moments[q]=sum;
   #pragma omp critical
   cerr<<q<<" "<<U(sum)<<" t "<<double(clock())/CLOCKS_PER_SEC<<endl;
 }
 for(int t=1;t<nt;t++)for(int i=0;i<N;i++){assert(total[0][i]<=UINT64_MAX-total[t][i]);total[0][i]+=total[t][i];}
 for(int q:pr)if(pos<=q&&q<=limit)cout<<q<<" "<<setting(q,mode)<<" "<<moments[q]<<endl;
 ofstream(string(argv[7]),ios::binary).write((char*)total[0].data(),N*8);
}
