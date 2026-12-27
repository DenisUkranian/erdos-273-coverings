// Independent prefix-sum computation: for each t fill the indicator on the
// exponent box, then take prefix sums along four axes and pointwise maxima.
#include <bits/stdc++.h>
using namespace std;
int main(){
 const int na=31,nb=19,nc=13,nd=11,N=na*nb*nc*nd;
 vector<int> v(N),best(N);auto id=[&](int a,int b,int c,int d){return ((a*nb+b)*nc+c)*nd+d;};
 const int M=105; int pw[4][31];int pr[]={2,3,5,7};
 for(int i=0;i<4;i++){pw[i][0]=1;for(int j=1;j<31;j++)pw[i][j]=pw[i][j-1]*pr[i]%M;}
 for(int t=0;t<M;t++)if(gcd(t,M)==1){
  for(int a=0;a<na;a++)for(int b=0;b<nb;b++)for(int c=0;c<nc;c++)for(int d=0;d<nd;d++){
   int r=pw[0][a]*pw[1][b]%M*pw[2][c]%M*pw[3][d]%M;
   int i=id(a,b,c,d);v[i]=gcd(2*t*r+1,M)==1;
   if(a)v[i]+=v[i-nb*nc*nd];
  }
  for(int a=0;a<na;a++)for(int b=1;b<nb;b++)for(int c=0;c<nc;c++)for(int d=0;d<nd;d++){int i=id(a,b,c,d);v[i]+=v[i-nc*nd];}
  for(int a=0;a<na;a++)for(int b=0;b<nb;b++)for(int c=1;c<nc;c++)for(int d=0;d<nd;d++){int i=id(a,b,c,d);v[i]+=v[i-nd];}
  for(int a=0;a<na;a++)for(int b=0;b<nb;b++)for(int c=0;c<nc;c++)for(int d=1;d<nd;d++){int i=id(a,b,c,d);v[i]+=v[i-1];}
  for(int i=0;i<N;i++)best[i]=max(best[i],v[i]);
 }
 for(int a=0;a<na;a++)for(int b=0;b<nb;b++)for(int c=0;c<nc;c++)for(int d=0;d<nd;d++)cout<<a<<' '<<b<<' '<<c<<' '<<d<<' '<<best[id(a,b,c,d)]<<'\n';
}
