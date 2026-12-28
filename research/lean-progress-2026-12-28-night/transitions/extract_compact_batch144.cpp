// Verification-only independent source-law replay; no C-grid search.
#include <bits/stdc++.h>
using namespace std; using U=uint64_t; using Z=__uint128_t;
constexpr int W=15015,K=2048,VMAX=240000;
constexpr U SP=1ULL<<52,Q=1ULL<<48,SCALE=SP/Q;
U fl(Z a,Z b){if(!b)abort(); Z t=a/b;assert(t<=UINT64_MAX);return U(t);}
U ce(Z a,Z b){return fl(a+b-1,b);}
void checked_add(U& x,U y){assert(x<=UINT64_MAX-y);x+=y;}
int main(int argc,char**argv){
 int maxq=argc>1?atoi(argv[1]):1021;
 string prefix=argc>2?argv[2]:"pair1923_frames17/frame";
 int count;cin>>count;assert(count==6532);string line;getline(cin,line);
 vector<int>unit,loc(W,-1),Ns;
 for(int r=0;r<W;r++)if(gcd(r,W)==1){loc[r]=unit.size();unit.push_back(r);}
 int L=unit.size();assert(L==5760);
 for(int N=1;N<=K;N++){int k=N;while(k%2==0)k/=2;while(k%3==0)k/=3;if(k==1)Ns.push_back(N);}
 vector<vector<U>>D(K+1);vector<map<int,U>>E(K+1);
 for(int N:Ns)D[N].resize(L);E[1][1]=SP;
 U miss=0,Zup=SP,jobs=0;
 auto isprime=[](int n){for(int d=2;d*d<=n;d++)if(n%d==0)return false;return n>=2;};
 for(int q=31;q<=1021;q++)if(isprime(q)){
   getline(cin,line);istringstream iss(line);int r,c;iss>>r>>c;assert(r==q&&1000<c&&c<=1350);
   set<int> vs;U dm=0,em=0;int dcount=0,ecount=0;
   for(int N:Ns){for(U w:D[N])if(w){checked_add(dm,w);dcount++;}for(auto [v,w]:E[N]){checked_add(em,w);ecount++;vs.insert(v);}}
   U represented=dm+em;assert(represented>=dm&&represented<=Zup);
   checked_add(jobs,vs.size());
   checked_add(miss,ce(Z(Zup-represented)*c*(q+1),Z(1000)*SCALE*q*q));
   checked_add(miss,ce(Z(Zup)*c,Z(1000)*SCALE*q*q*(q-1)));
   cout<<q<<" "<<c<<" "<<dm<<" "<<em<<" "<<Zup<<" "<<miss<<" "<<dcount<<" "<<ecount<<" "<<vs.size()<<"\n";
   checked_add(Zup,ce(Z(Zup)*c,Z(1000)*(q-1)));
   vector<array<int,4>>p(L);
   U pows[4]={1,U(q),U(q)*q,U(q)*q*q};
   for(int j=0;j<L;j++)for(int h=0;h<=3;h++){p[j][h]=loc[U(unit[j])*pows[h]%W];assert(p[j][h]>=0);}
   U atom[4]={fl(Z(SP)*(1000ULL*q-c),1000ULL*q),fl(Z(SP)*c*(q-1),Z(1000)*pows[2]),fl(Z(SP)*c*(q-1),Z(1000)*pows[3]),fl(Z(SP)*c,Z(1000)*pows[3])};
   vector<vector<U>>nd(K+1);vector<map<int,U>>ne(K+1);
   for(int N:Ns)nd[N].resize(L);
   // Exact source distinction: D is rounded per individual source key,
   // NOT after grouping. The latter is a different valid lower law.
   for(int N:Ns)for(int e=0;e<=3;e++){int m=N*(e+1);if(m>K)continue;
     U a=atom[e];if(!a)continue;
     for(int j=0;j<L;j++)if(U w=D[N][j]){
       U y=fl(Z(w)*a,SP);
       if(y)for(int h=0;h<=e;h++)checked_add(nd[m][p[j][h]],y);
     }
     for(auto [v,w]:E[N]){
       U y=fl(Z(w)*a,SP);if(!y)continue;
       for(int h=0;h<=e;h++){U v2=U(v)*pows[h];
         if(v2<=VMAX)checked_add(ne[m][int(v2)],y);
         else {int j=loc[v2%W];assert(j>=0);checked_add(nd[m][j],y);}
       }
     }
   }
   D.swap(nd);E.swap(ne);
   if(q>787 && q<=maxq){
      ofstream f(prefix+"_"+to_string(q)+".bin",ios::binary);
      for(int N:Ns){
        for(int j=0;j<L;j++)if(U w=D[N][j]){uint32_t key=(uint32_t(N)<<18)|uint32_t(unit[j]);f.write((char*)&key,4); f.write((char*)&w,8);}
        for(auto [v,w]:E[N]){uint32_t key=(uint32_t(N)<<18)|uint32_t(v)|0x80000000U;f.write((char*)&key,4);f.write((char*)&w,8);}
      }
   }
 }
 cerr<<"jobs "<<jobs<<" missing "<<miss<<" finalZ "<<Zup<<"\n";
 assert(jobs==671964&&miss==55438272242ULL&&Zup==10811515766491871ULL);
}
