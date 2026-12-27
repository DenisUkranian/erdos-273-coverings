// Nonuniform caps and exact prices for a partially specified prefix.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <tuple>
#include <unordered_map>
#include <vector>
#include <ctime>
#include <numeric>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
using namespace std;
using I=int64_t;
using Z=__int128_t;
constexpr I S=1000000000000000LL;
#ifdef EARLY_TEN
constexpr I goal=94140000000000LL;
constexpr int K=10;
#elif defined(EARLY_TWELVE)
constexpr int K=12;
I goal;
#else
constexpr I goal=96140000000000LL;
constexpr int K=11;
#endif
constexpr int cap[]={166,171,174,175,196,197,196,200,208,220,229,232};
constexpr int top=199;
constexpr I limits[]={1000000,10000000,100000000,1000000000,24000000000};
constexpr int COUNT=5;
I up(Z n,Z d){
    assert(n>=0 && d>0);
    Z z=(n+d-1)/d;
    assert(z<500*S);
    return I(z);
}
vector<int> primes;
void sieve(){
    vector<bool> ok(top+1,true);
    for(int i=2;i<=top;i++)if(ok[i]){
        primes.push_back(i);
        for(int k=i*i;k<=top;k+=i)ok[k]=false;
    }
    assert(primes.back()==top);
}
bool reject(I m){
    for(int p:primes) {
        if(p*p>m)return false;
        if(p>97)break;
        if(m%p==0)return true;
    }
    I z=1,a=2;
    for(I r=m-1;r;r>>=1){
        if(r&1)z=I(Z(z)*a%m);
        a=I(Z(a)*a%m);
    }
    return z!=1;
}
constexpr int C=100000;
vector<int> memo[top+1];
I rejectNumerator(I d,int q,I den) {
    if(d<C){
        if(memo[q].empty())memo[q].resize(C,-1);
        if(memo[q][d]>=0)return memo[q][d];
    }
    I y=0;
    for(I k=q;k<=den && d<=50000000000000LL/k;k*=q) {
        if(reject(2*d*k+1))y+=den/k;
    }
    assert(y<=den/(q-1));
    if(d<C)memo[q][d]=int(y);
    return y;
}
// Every multiplier in the untested part is a unit modulo 105.
unordered_map<I,int> avoid;
void makeWheel(){
    vector<I> a{1};
    for(int p:{2,3,5,7})for(size_t i=0;i<a.size();i++)
        if(a[i]<=limits[COUNT-1]/p)a.push_back(p*a[i]);
    unordered_map<I,int> ind;
    vector<pair<int,int>> edges;
    for(int i=0;i<int(a.size());i++)ind[a[i]]=i;
    for(int p:{2,3,5,7})for(int i=0;i<int(a.size());i++)if(a[i]%p==0){
        int j=ind.at(a[i]/p);assert(j<i);edges.emplace_back(i,j);
    }
    vector<int> off(a.size()),best(a.size(),1000000);
    for(int t=1;t<105;t++)if(gcd(t,105)==1){
        for(int i=0;i<int(a.size());i++)off[i]=gcd(I(105),2*t*a[i]+1)>1;
        for(auto [i,j]:edges)off[i]+=off[j];
        for(int i=0;i<int(a.size());i++)best[i]=min(best[i],off[i]);
    }
    for(int i=0;i<int(a.size());i++)avoid.emplace(a[i],best[i]);
}
// atom and tail are lower bounds, first is an upper bound.
// allBad counts the guaranteed wheel rejections among all divisors.
// looseBad only counts the part with an unspecified earlier prime.
struct Item{
    I n,atom,tail;
    int tau,allBad,looseBad;
};
struct State{
    vector<Item> v{{1,S/2,S/2,1,0,0}};
    vector<pair<int,int>> edges;
    I first=S/2;
    int fixed=1,rank;
    void add(int p,int c,I y,bool loose){
        first=up(Z(first)*(100*(p-1)+c),100*(p-1));
        int k=v.size();
        for(int j=0;j<k;j++){
            auto u=v[j];
            v[j].atom=I(Z(u.atom)*(100*p-c)/(100*p));
            I a=u.atom,t=u.tail;
            for(int e=1;u.n<=y/p;e++){
                u.n*=p;
                a=e==1?I(Z(a)*c*(p-1)/(100*p*p)):a/p;
                t=e==1?I(Z(t)*c/(100*p)):t/p;
                int bad=p<=7?avoid.at(u.n):u.allBad*(e+1);
                int gain=loose?u.looseBad+e*u.allBad:0;
                v.push_back({u.n,a,t,u.tau*(e+1),bad,gain});
            }
        }
    }
    State(const vector<int>& prev,int known,I y):rank(prev.size()){
        assert(known<=rank&&rank<K);
        vector<int> ps{2,3,5,7};
        ps.insert(ps.end(),prev.begin(),prev.end());
        for(int i=0;i<int(ps.size());i++){
            add(ps[i],i<4?100:cap[i-4],y,i>=4+known);
            if(i==3+known)fixed=v.size();
        }
        unordered_map<I,int> ind;
        ind.reserve(v.size());
        for(int i=0;i<int(v.size());i++){
            bool ok=ind.emplace(v[i].n,i).second;
            assert(ok && v[i].tau<500000);
        }
        for(int p:ps)for(int i=0;i<int(v.size());i++)if(v[i].n%p==0){
            int j=ind.at(v[i].n/p);
            assert(j<i);
            edges.emplace_back(i,j);
        }
    }
    I price(int q)const{
        int c=cap[rank];
        I x=q-1,den=1;
        while(den<=2000000000LL/q)den*=q;
        vector<I> a(v.size());
        Z saved=0,clip=0;
        if(q<top){
            for(int i=0;i<fixed;i++){
                a[i]=rejectNumerator(v[i].n,q,den);
                saved+=Z(a[i])*v[i].tail;
            }
            for(auto [i,j]:edges)a[i]+=a[j];
        }
        for(int i=0;i<int(v.size());i++){
            I all=den*v[i].tau;
            I bad=(q==top?v[i].allBad:v[i].looseBad)*den;
            assert(a[i]*x+bad<=all);
            clip+=Z(v[i].atom)*min(c*(all-x*a[i]),(c-100)*den*x+c*bad);
        }
        I val=up(Z(first)*c,100*x)-I(saved*c/(100*den))-I(clip/(100*den*x));
        assert(val>=0);return val;
    }
};
using Key=tuple<vector<int>,int,int>;
struct Price{
    I value=S;
    int used=-1;
};
map<Key,Price> cache;
int calls=0,leaves=0,depth=0,expansions=0;
I worst=0;
struct Path {
    I sum=0;
    vector<pair<int,int>> steps;
    void take(int i,int q,I val){
        sum+=val;
        steps.push_back({i,q});
    }
};
struct Relax{
    vector<vector<int>> pref;
    vector<int> later;
    const vector<int> used;
    int cut,k;
    vector<map<int,Price*>> costs;
    Relax(const vector<int>& p,int r):used(p),cut(r),k(p.size()),costs(K){
        for(int i=4+r;i<int(primes.size());i++)later.push_back(primes[i]);
        assert(later.size()>K-k);
        vector<int> b;
        for(int j=0;j<K;j++){
            pref.push_back(b);
            if(j<k)costs[j][p[j]]=&cache[{b,j,p[j]}];
            else for(int l=j-k;l<int(later.size());l++)
                costs[j][later[l]]=&cache[{b,k,later[l]}];
            b.push_back(j<k?p[j]:later[j-k]);
        }
    }
    void improve(int j,const vector<int>& qs,int level){
        assert(level<COUNT);
        State st(pref[j],min(j,k),limits[level]);
        ++expansions;
        for(int q:qs){
            Price &w=*costs[j].at(q);
            assert(w.used<level);
            w.value=min(w.value,st.price(q));
            w.used=level;
        }
    }
    // State z permits the z-th or any later candidate. The last
    // candidate represents the full interval [199, infinity).
    Path maximum(){
        Path start;
        for(int i=0;i<k;i++)start.take(i,used[i],costs[i].at(used[i])->value);
        if(k==K)return start;
        int n=later.size();
        vector<Path> dp(n,start);
        for(int j=k;j<K;j++){
            Path best;
            vector<Path> next(n);
            for(int z=j-k;z<n;z++){
                if(dp[z].sum>=best.sum)best=dp[z];
                auto now=best;
                now.take(j,later[z],costs[j].at(later[z])->value);
                Path& dst=next[min(n-1,z+1)];
                if(now.sum>dst.sum)dst=std::move(now);
            }
            dp.swap(next);
        }
        Path high;
        for(auto &p:dp)if(p.sum>high.sum)high=p;
        assert(high.steps.size()==K);
        return high;
    }
    bool solve(int last){
        for(int i=0;i<K;i++){
            vector<int> qs;
            for(auto [q,w]:costs[i])if(w->used<0)qs.push_back(q);
            if(!qs.empty())improve(i,qs,0);
        }
        while(true){
            // Only a bound for a maximizing path needs refinement.
            auto path=maximum();
            if(path.sum<=goal){
                ++leaves;depth=max(depth,cut);worst=max(worst,path.sum);
                cout<<"leaf "<<cut<<" "<<path.sum;
                for(int q:used)cout<<" "<<q;
                cout<<endl;return true;
            }
            int low=last,which=-1,prime=0;
            for(auto [i,q]:path.steps){
                int level=costs[i].at(q)->used;
                if(level<low)low=level,which=i,prime=q;
            }
            if(which==-1){
                cerr<<"split "<<cut<<" "<<path.sum<<" via ";
                for(auto [i,q]:path.steps)cerr<<q<<" ";
                cerr<<double(clock())/CLOCKS_PER_SEC<<endl;
                return false;
            }
            improve(which,{prime},low+1);
        }
    }
};
void visit(vector<int>& used,int cut){
    ++calls;
    int last=cut<=5?1:cut<=7?2:used.size()>=10?4:3;
    Relax r(used,cut);
    if(r.solve(last))return;
    assert(used.size()<K&&cut<19);
    used.push_back(primes[4+cut]);
    visit(used,cut+1);
    used.pop_back();
    visit(used,cut+1);
}
int main(){
    sieve();makeWheel();
    for(int m=31;m>=0;m--){
        vector<int> p;
        for(int i=0;i<5;i++)if(m>>i&1)p.push_back(primes[4+i]);
#ifdef EARLY_TWELVE
        goal=(m&15)==15?98350000000000LL:96150000000000LL;
#endif
        visit(p,5);
        cerr<<"mask "<<m<<" "<<calls<<" "<<leaves<<" "<<worst<<" "<<expansions<<" "<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
    assert(calls+32==2*leaves);
    cout<<"done "<<calls<<" "<<leaves<<" "<<worst<<" "<<depth<<" "<<expansions<<endl;
}
