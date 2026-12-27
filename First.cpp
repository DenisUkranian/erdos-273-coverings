// Uniform loss comparison when no modulus has a factor 11, 13 or 17.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
using namespace std;
using I=int64_t;
using Z=__int128_t;
constexpr I S=1000000000000000LL;
constexpr int START=19, W=15015, Y=30000000, T=160000, F=170, K=1024;
constexpr int STOP=20000, LAST=20000000, U=256;
I up(Z x,Z y) {
    assert(x>=0 && y>0);
    Z r=(x+y-1)/y;
    assert(r<=INT64_MAX);
    return I(r);
}
vector<int> primes,d{1},tau;
vector<pair<int,int>> edges;
void init() {
    vector<bool> ok(LAST+1,true);
    for(int p=2;p<=LAST;p++) if(ok[p]) {
        primes.push_back(p);
        if(p<=LAST/p) for(int n=p*p;n<=LAST;n+=p) ok[n]=false;
    }
    for(int p:{2,3,5,7}) for(size_t i=0;i<d.size();i++)
        if(d[i]<=Y/p) d.push_back(d[i]*p);
    sort(d.begin(),d.end());
    assert(adjacent_find(d.begin(),d.end())==d.end());
    tau.assign(d.size(),1);
    for(int p:{2,3,5,7}) for(int i=0;i<int(d.size());i++) if(d[i]%p==0) {
        int j=int(lower_bound(d.begin(),d.end(),d[i]/p)-d.begin());
        assert(j<i && d[j]*p==d[i]);
        edges.emplace_back(i,j);
        tau[i]+=tau[j];
    }
}
bool allowed(I n) {
    for(int p:primes) {
        if(p>1000 || p*p>n) return true;
        if(n%p==0) return false;
    }
    assert(false);
    return true;
}
struct Curve {
    I mean=0;
    array<I,F+1> mass{},below{};
    I get(int u) const {
        u=min(u,F*U);
        int k=(u+U-1)/U;
        I r=mean-below[k]-I(Z(mass[k])*u/U);
        assert(r>=0 && r<=mean);
        return r;
    }
};
I second=0;
Curve compute(int t,bool wheel) {
    Curve g;
    g.mean=35*S/16;
    vector<int> c(d.size());
    for(int i=0;i<int(d.size());i++) {
        I x=2LL*d[i]*t+1;
        c[i]=wheel?gcd(x,I(W))==1:allowed(x);
        if(!c[i]) g.mean-=S/(2*d[i]);
    }
    for(auto [i,j]:edges) c[i]+=c[j];
    I v=105*S/4;
    for(int i=0;i<int(d.size());i++) {
        assert(c[i]<=tau[i]);
        I p=4*S/(35LL*d[i]);
        v-=p*(I(tau[i])*tau[i]-I(c[i])*c[i]);
        g.mass[min(c[i],F)]+=p;
    }
    if(wheel) second=max(second,v);
    for(int i=1;i<=F;i++) g.below[i]=g.below[i-1]+(i-1)*g.mass[i-1];
    for(int i=F;i>0;i--) g.mass[i-1]+=g.mass[i];
    return g;
}
vector<Curve> wheel;
vector<I> cache(F*U+1,-1);
I upper(int u) {
    u=min(u,F*U);
    I &v=cache[u];
    if(v<0) for(const auto &g:wheel) v=max(v,g.get(u));
    return v;
}
pair<I,I> cap(int p) {
    if(p<=47) return {27,20};
    if(p<=100) return {5,4};
    if(p<=5000) return {4,3};
    if(p<=STOP) return {3,2};
    return {5,3};
}
// A cell counts one copy per divisor, with zero denoting an aggregated large divisor.
using Table=map<pair<int,int>,I>;
Table advanceTable(const Table& table,I p,I a,I b) {
    Table out;
    for(auto [key,w]:table) {
        auto [r,v]=key;
        if(v>T/p) v=0;
        out[{r,v}]+=I(Z(w)*(b*p-a)/(b*p));
        I e=I(Z(w)*a*(p-1)/(b*p*p));
        for(int i=1;e && i<=9 && (i+1)*r<=K;i++,e/=p) {
            int u=v;
            for(int j=0;j<=i;j++) {
                out[{(i+1)*r,u}]+=e;
                u=u<=T/(p*p)?int(u*p):0;
            }
        }
    }
    for(auto it=out.begin();it!=out.end();) {
        if(it->second<16) it=out.erase(it);
        else ++it;
    }
    return out;
}
int main() {
    init();
    for(int i=1;i<W;i++) if(gcd(i,W)==1) wheel.push_back(compute(i,true));
    assert(wheel.size()==5760);
    map<int,Curve> exact;
    for(int i=START;i<=T;i++) if(gcd(i,2*W)==1) exact.emplace(i,compute(i,false));
    I maxMean=upper(0),mean=S,early=0,late=0;
    Z weight=second;
    Table table{{{1,1},S}};
    cout<<"smooth "<<d.size()<<" "<<maxMean<<" "<<second<<endl;
    for(I q:primes) if(q>=START) {
        auto [a,b]=cap(int(q));
        if(q<=STOP) {
            Z z=Z(mean)*maxMean;
            for(auto [key,w]:table) {
                auto [k,v]=key;
                int u=int((q-1)*(a-b)*U/(a*k));
                I hi=upper(u);
                z-=Z(w)*(maxMean-hi);
                if(v) for(I m=v*q,pw=q;m<=T;m*=q,pw*=q) {
                    I lo=min(hi,exact.at(int(m)).get(u));
                    z-=Z(w)*(q-1)*(hi-lo)/pw;
                }
            }
            early+=up(z*a,Z(S)*b*(q-1));
            if(q==97 || q==499 || q==4999 || q==19997) cout<<q<<" "<<early<<endl;
            table=advanceTable(table,q,a,b);
            mean+=up(Z(mean)*a,b*(q-1));
        } else late+=up(weight*a*a,4*b*(a-b)*(q-1)*(q-1));
        weight+=up(weight*a*(3*q-1),b*(q-1)*(q-1));
        assert(weight<Z(S)*200000);
    }
    I tail=up(27*weight,20*(LAST-30030));
    cout<<early<<" "<<late<<" "<<tail<<" "<<early+late+tail<<" / "<<S<<endl;
    assert(early+late+tail<12*S/125);
}
