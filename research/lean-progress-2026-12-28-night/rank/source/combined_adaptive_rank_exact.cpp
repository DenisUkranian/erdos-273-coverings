// Exact interval backwards mixed-only K* recursion, outward pure mixture.
#include <bits/stdc++.h>
using namespace std;using U=uint64_t;using I=__uint128_t;
#ifdef NDEBUG
#error Assertions required
#endif
const I S=1000000000000000ULL,W=1000000000000000ULL,RR=1000000000ULL;
I mul(I a,I b){assert(!a||b<=I(-1)/a);return a*b;}
I ce(I a,I b){assert(b);return a/b+(a%b!=0);}
I readi(){string s;cin>>s;I z=0;for(char c:s){assert(c>='0'&&c<='9');z=mul(z,10)+c-'0';}return z;}
string si(I a){if(!a)return"0";string s;while(a){s+=char('0'+a%10);a/=10;}reverse(s.begin(),s.end());return s;}
I addI(I a,I b){assert(a<=I(-1)-b);return a+b;}
struct Row{U q,cn,cd,E,shift;I k3,k1,su,om;};
int main(int argc,char**argv){
 int N=argc>1?atoi(argv[1]):2048;assert(N>=256&&N<=8192);U K,n;cin>>K>>n;I R=readi(),C=readi();U cut;cin>>cut;assert(R==S*RR&&K<=20&&n==6532);vector<Row> rs(n);
 for(auto&r:rs){cin>>r.q>>r.cn>>r.cd>>r.E>>r.shift;r.k3=readi();r.k1=readi();r.su=readi();r.om=readi();assert(r.cn>r.cd&&r.cn<r.q*r.cd);}
 vector<vector<U>> law(n,vector<U>(N+1));vector<U> a(N+1),b(N+1);a[1]=W;
 for(U j=0;j<n;j++){
  auto r=rs[j];U q=r.q,cn=r.cn,cd=r.cd;law[j]=a;fill(b.begin(),b.end(),0);
  U full=0;for(int t=1;t<=N;t++)if(a[t]){
   full+=a[t];b[t]+=U(mul(a[t],cd*q-cn)/(cd*q));I num=mul(mul(a[t],cn),q-1),den=mul(cd,mul(q,q));
   for(int e=1;t*(e+1)<=N&&num>=den;e++){
    U w=U(num/den);assert(w<=W);b[t*(e+1)]+=w;if(den>num/q)break;den*=q;
   }
  }
  assert(full<=W&&accumulate(b.begin(),b.end(),U(0))<=full);a.swap(b);
 }
 vector<I> lo(N+1),hi(N+1),nl(N+1),nh(N+1);
 for(int t=1;t<=N;t++){I num=mul(C,mul(t,mul(t,t)));lo[t]=num/RR;hi[t]=ce(num,RR);}
 for(int j=int(n)-1;j>=0;j--){
  auto r=rs[j];U q=r.q,cn=r.cn,cd=r.cd,p=q-1,E=r.E;bool active=q<=cut;
  vector<pair<U,U>> coeff;U total=0;for(int t=1;t<=N;t++){
   I up=0,low=0;I den=I(q)*q;
   for(U e=1;e<=E;e++,den=mul(den,q)){
    U u=t*(e+1);I vhi,vlo;
    if(u<=U(N)){vhi=hi[u];vlo=lo[u];}
    else{I cube=mul(u,mul(u,u));vhi=min(ce(mul(r.k3,cube),RR),ce(addI(mul(r.k1,u),mul(r.su,cube)),RR));vlo=0;}
    up=addI(up,ce(mul(vhi,q-1),den));low=addI(low,mul(vlo,q-1)/den);
   }
   I cube=mul(t,mul(t,t));up=addI(up,ce(mul(r.om,cube),RR));assert(low<=up);
   I x=mul(cn,mul(K,t-1)),y=mul(cn-cd,p),d=mul(cd,p);
   U bn=cn,bd=cd;if(active&&x<y){bn=p;bd=p-K*(t-1);assert(bd>0);}
   I ownhi=x>y?ce(mul(x-y,S),d):0,ownlo=x>y?mul(x-y,S)/d:0;
   I hhi=y>x?ce(mul(y-x,S),d):0,hlo=y>x?mul(y-x,S)/d:0;
   auto mix=[&](I f,I delta,U num,U de,bool upper){
    assert(num<de*q);I a=mul(f,de*q-num),b=mul(delta,num);
    return upper?addI(ce(a,mul(de,q)),ce(b,de)):addI(a/(mul(de,q)),b/de);
   };
   I e1h=mix(hi[t],up,bn,bd,true),e2h=mix(hi[t],up,cn,cd,true);
   I e1l=mix(lo[t],low,bn,bd,false),e2l=mix(lo[t],low,cn,cd,false);
   nh[t]=addI(ownhi,active?max(e1h,e2h>hlo?e2h-hlo:I(0)):e2h);
   nl[t]=addI(ownlo,active?max(e1l,e2l>hhi?e2l-hhi:I(0)):e2l);assert(nl[t]<=nh[t]);
   // Bound pure increment with r=min(1,c*Delta). Use a LOWER retained mass
   // of (1-r) times the constant-cap prior state, rest charged cP.
   U w=law[j][t];if(x<y&&w){
    I u=mul(q,up),v=lo[t];I Du=u>v?u-v:0;
    if(active&&q<=251)cout<<"d "<<q<<" "<<K*(t-1)<<" "<<w<<" "<<si(Du)<<" "<<si(mul(q,S))<<"\n";
    I dr=mul(mul(cd,q),S),nr=mul(cn,Du);
    U z=!active?w:nr>=dr?0:U(mul(w,dr-nr)/dr);assert(z<=w);if(z){coeff.emplace_back(K*(t-1),z);total+=z;}
   }
  }
  lo.swap(nl);hi.swap(nh);assert(total<=W);
  cout<<"q "<<q<<" "<<cn<<" "<<cd<<" "<<r.shift<<" "<<total<<" "<<coeff.size();for(auto [a,b]:coeff)cout<<" "<<a<<" "<<b;cout<<"\n";
  if(q==31||q==37||q==43||q==67||q==251||q==1021||q==65521)cerr<<"q "<<q<<" mixed interval T1 "<<si(lo[1])<<" "<<si(hi[1])<<"\n";
 }
 cout<<"root "<<K<<" "<<N<<" "<<si(lo[1])<<" "<<si(hi[1])<<"\n";
}
