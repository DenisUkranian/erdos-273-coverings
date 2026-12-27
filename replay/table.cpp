#include "high.h"
constexpr int H=6,R=144,G=2;
int cell(I n){
 int a=0,b=0,c=0;
 while(n%2==0&&a<5)n/=2,a++;
 while(n%3==0&&b<3)n/=3,b++;
 while(n%5==0&&c<2)n/=5,c++;
 return a+6*b+24*c+72*(n%7==0);
}
using Vec=array<I,R>;
int main(){
 int hi=23;
 for(int i=2;i<=hi;i++){bool p=true;for(auto j:P)if(i%j==0)p=false;if(p)P.push_back(i);}
 for(int q:P){
  int h=v.size();
  if(q>=11){
   I den=I(q)*q*q*q*q;vector<I> omitted(h);
   vector<array<I,G>> load(h);
   vector<pair<I,I>> sel[G];
   for(int i=0;i<h;i++)for(int j=0;j<G;j++){
     I f=v[i].first,g=j?H:2;
     
     if(j||f%3!=0){
       if(!j)omitted[i]=3;
       for(I x=q;x<=den;x*=q){
         I candidate=g*f*x+1;
         if(prime(candidate))load[i][j]+=3*den/x;
         else if(j==0&&powm(2,candidate-1,candidate)==1&&powm(3,candidate-1,candidate)==1&&powm(5,candidate-1,candidate)==1&&powm(7,candidate-1,candidate)==1&&powm(11,candidate-1,candidate)==1)omitted[i]+=3*(den/x)*(q-1);
       }
     }
     if(load[i][j]&&f<=500)sel[j].emplace_back(f,load[i][j]);
   }
   wt.assign(h,0);aggregate(q,[&](int i,int j){for(int k=0;k<G;k++)load[j][k]+=load[i][k];omitted[j]+=omitted[i];});

   for(auto&l:sel)sort(l.begin(),l.end(),[](auto a,auto b){return a.second*b.first>b.second*a.first;});
   int A=min(15,int(sel[0].size())),B=min(160,int(sel[1].size()));
   int len=A+B+A*B;vector<Vec> matrix(len+2);Z unit=Z(2*H)*den*16384,penalty=0;
   for(int i=0;i<h;i++){
     auto [n,w]=v[i];I X=load[i][0],Y=load[i][1];
     I ex=max(0LL,X-den),ey=max(0LL,Y-den),full=max(0LL,X+Y-den);
     I together=full-ex-ey;
     if(!full||!w)continue;penalty+=Z(2)*w*omitted[i];
     int k=cell(n);
     I total0=Z(w)*ex/unit,total1=Z(w)*(full-ex)/unit;
     {
       I aa[15]={},bb[160]={};
       for(int a=0;a<A;a++)if(n%sel[0][a].first==0)aa[a]=sel[0][a].second;
       for(int b=0;b<B;b++)if(n%sel[1][b].first==0)bb[b]=sel[1][b].second;
       auto solo=[&](){
        for(int a=0;a<A;a++){
          I u=min(aa[a],ex);aa[a]-=u;ex-=u;
          I x=Z(w)*u/unit;matrix[a][k]+=x;total0-=x;
        }
        for(int b=0;b<B;b++){
          I u=min(bb[b],ey);bb[b]-=u;ey-=u;
          I x=Z(w)*u/unit;matrix[A+b][k]+=x;total1-=x;
        }
       };
       solo();
       I z=together;
       for(int b=0;b<B&&z;b++)if(bb[b])for(int a=0;a<A&&z&&bb[b];a++){
         I u=min({aa[a],bb[b],z});aa[a]-=u;bb[b]-=u;z-=u;
         I x=Z(w)*u/unit;matrix[A+B+b*A+a][k]+=x;total1-=x;
       }
       // All unmatched interaction mass is relaxed to a shell maximum.
     }
     assert(total0>=0&&total1>=0);
     matrix[len][k]+=total0;matrix[len+1][k]+=total1;
   }
   cout<<q<<" "<<A<<" "<<B<<" "<<I((penalty+unit*(q-1)-1)/(unit*(q-1)))<<endl;
   for(auto&v:matrix){for(I x:v)cout<<x<<" ";cout<<'\n';}
cerr<<q<<" "<<h<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
  }
  if(q==hi)break;grow(q);
 }
}

