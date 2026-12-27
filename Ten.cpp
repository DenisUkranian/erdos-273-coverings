// Adaptive support bounds for nine early primes and the entire suffix.
#define EP273_TEN
#include "Nine.cpp"
#include <numeric>

// At a node we know exactly which primes among the first r occur.
// Advance the cut only if a relaxation does not settle the whole subtree.
constexpr I TARGET = 95600000000000;
constexpr int K=9;
int leaves=0, tests=0, refinements=0, maxdepth=0;
I maximum=0;
int root[45];
I cost(vector<int> const& prev, int count, int y) {
    int known=prev.size();
    vector<int> bound(prev);
    I sum=0;
    vector<int> past;
    for(int q:prev) {
        sum+=State(past,int(past.size()),y).loss(q);
        past.push_back(q);
    }
    if(known==K) return sum;
    vector<int> qs;
    for(int j=4+count;primes[j]<=Q;j++) qs.push_back(primes[j]);
    int n=qs.size();
    assert(n>0 && qs.back()==Q && n>K-known);
    vector<I> dp(n,sum);
    while(int(bound.size())<K) {
        State st(bound,known,y);
        vector<I> next(n);
        I high=0;
        int start=bound.size()-known;
        for(int j=start;j<n;j++) {
            high=max(high,dp[j]);
            int target=min(n-1,j+1);
            I now=high+st.loss(qs[j]);
            if(now>TARGET)return now;
            next[target]=max(next[target],now);
        }
        bound.push_back(qs[start]);
        dp.swap(next);
    }
    return *max_element(dp.begin(),dp.end());
}
void check(vector<int>& prev,int count) {
    ++tests;
    I h=cost(prev,count,3000000);
    if(h>TARGET && count>=6) {
        ++refinements;
        h=cost(prev,count,40000000);
    }
    if(h>TARGET && count>=9)h=cost(prev,count,300000000);
    if(h<=TARGET) {
        ++leaves;
        maximum=max(maximum,h);
        maxdepth=max(maxdepth,count);
        ++root[count];
        return;
    }
    if(prev.size()==K || count>=15) {
        cerr<<"FAILED "<<count<<" "<<h;
        for(int p:prev)cerr<<" "<<p;
        cerr<<endl;
        exit(1);
    }
    int q=primes[4+count];
    prev.push_back(q);
    check(prev,count+1);
    prev.pop_back();
    check(prev,count+1);
}
I smoothThird(){
 const I Y=2000000000, W=15015;
 vector<I> a{1};
 for(I p:{2,3,5,7})for(size_t i=0;i<a.size();i++)if(a[i]<=Y/p)a.push_back(a[i]*p);
 sort(a.begin(),a.end());
 int n=a.size();
 vector<I> count(n,1),hit(n);
 vector<pair<int,int>> edges;
 for(int p:{2,3,5,7})for(int i=0;i<n;i++)if(a[i]%p==0) {
  int j=lower_bound(a.begin(),a.end(),a[i]/p)-a.begin();
  assert(a[j]*p==a[i]&&j<i);
  count[i]+=count[j];
  edges.emplace_back(i,j);
 }
 vector<int> units(W);
 for(int t=0;t<W;t++)units[t]=gcd(I(t),W)==1;
 Z top=Z(S)/2,bot=1;
 for(I p:{2,3,5,7}){I h=(p-1)*(p-1)*(p-1);top*=h+7*p*p-2*p+1;bot*=h;}
 I base=I((top+bot-1)/bot),high=0;
 int arg=0,total=0;
 for(I t=0;t<W;t++) if(gcd(t,I(105))==1){
  total++;
  for(int i=0;i<n;i++)hit[i]=units[(2*a[i]*t+1)%W];
  for(auto [i,j]:edges)hit[i]+=hit[j];
  I v=base;
  for(int i=0;i<n;i++){
   I b=count[i],c=hit[i];
   assert(b>=c && b<1000000);
   v-=I(Z(4)*S*(b*b*b-c*c*c)/(35*a[i]));
  }
  assert(v>=0);
  if(v>high)high=v,arg=t;
 }
 cout<<n<<" "<<total<<" "<<base<<" "<<high<<" "<<arg<<endl;
 assert(total==6864 && n==5842 && high<=317*S);
 return high;
}

// Each suffix charge is rounded up to a multiple of 10^{-23} times
// the starting cubic moment. The finer scale pays for all roundings.
I cubicTail(int cutoff) {
    const Z P = Z(S)*100000000;
    Z u = (5*P-1)/(Z(N-30030)*(N-30030))+1;
    for(auto i=primes.rbegin();*i>cutoff;++i) {
        Z q=*i, x=q-1, y=x*x*x;
        // c=7/4, so 4c^3/(27(c-1)^2) = 343/243.
        Z denom=243*y;
        Z charge=(343*P+denom-1)/denom;
        Z increase=(u*7*(7*q*q-2*q+1)+4*y-1)/(4*y);
        assert(u<P/100000);
        u+=charge+increase;
    }
    Z v=317*P;
    for(int i=4;i<4+K;i++){
        Z q=primes[i],x=q-1,y=x*x*x;
        v+=(v*7*(7*q*q-2*q+1)+4*y-1)/(4*y);
    }
    assert(v<32750*P);
    return up(32750*u,100000000);
}

int main(){
    smoothThird();
    sieve();
    I tail=cubicTail(3600);
    cout<<"suffix "<<tail<<endl;
    assert(TARGET+tail<96200000000000LL);
    for(int m=31;m>=0;--m){
        vector<int> p;
        for(int i=0;i<5;i++)if(m>>i&1)p.push_back(primes[4+i]);
        check(p,5);
        cout<<"mask "<<m<<" "<<tests<<" "<<leaves<<" "<<maximum<<endl;
    }
    for(int i=5;i<=maxdepth;i++)cout<<"cut "<<i<<" "<<root[i]<<endl;
    assert(2*leaves==tests+32 && maximum<=TARGET);
    cout<<"total "<<maximum+tail<<endl;
    cout<<"tests "<<tests<<" refined "<<refinements<<" max "<<maximum<<endl;
}
