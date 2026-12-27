// A uniform bound on the loss in excess of one fee per modulus.
// All arithmetic entering the comparison uses integers. See COUNT.md.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <vector>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
using namespace std;
using I = int64_t;
using Z = __int128_t;
constexpr I S = 100000000000000LL, L = 1250000, fee = S/L;
constexpr int R = 10000;
static_assert(S%L == 0 && 64*L < R*(R-1));
static_assert(64*L < 11LL*13*17*19*23*29*31);
I small(Z x) {
    assert(INT64_MIN<=x && x<=INT64_MAX);
    return I(x);
}
I up(Z a, Z b) { assert(a>=0 && b>0); return small((a+b-1)/b); }
I down(Z a, Z b) { assert(a>=0 && b>0); return small(a/b); }
int h(int p) {
    return p<=7?20:p<=13?36:p<=19?34:p==23?37:40;
}
struct Fraction {
    I a=1,b=1;
    Fraction times(I x,I y) const {
        I u=small(Z(a)*x),v=small(Z(b)*y),g=gcd(u,v);
        return {u/g,v/g};
    }
};
vector<int> primes,lp;
vector<Fraction> m,psi;
void init() {
    // At most min(5, number of earlier primes above 7) nontrivial caps.
    const int D=32*L/29;
    lp.resize(D+1);
    for(int p=2;p<=D;p++) if(!lp[p]) {
        primes.push_back(p);
        for(int i=p;i<=D;i+=p) lp[i]=p;
    }
    m.resize(D+1);
    psi.resize(D+1);
    for(int i=2;i<=D;i++) {
        int p=lp[i],j=i/p;
        m[i]=m[j].times(j%p?h(p):20,20*p);
        if(j%p) psi[i]=psi[j].times(20*p-h(p),h(p));
        else if(j/p%p) psi[i]=psi[j/p].times(20LL*p*(p-1),h(p));
        else psi[i]=psi[j].times(p,1);
    }
}
bool prime(I n) {
    assert(n<=64*L+1 && n>1);
    for(I p:primes) {
        if(p*p>n) return true;
        if(n%p==0) return false;
    }
    assert(false);
    return false;
}
struct Cell {
    int n;
    I lo,hi;
};
struct Grid {
    vector<Cell> v;
    vector<pair<int,int>> edges;
    Grid(int q,int Y) {
        if(!Y) return;
        v.push_back({1,S,S});
        for(int p:primes) {
            if(p>=q) break;
            I a=h(p),b=20*p;
            int k=int(v.size());
            for(int j=0;j<k;j++) {
                Cell z=v[j];
                v[j].lo=down(Z(z.lo)*(b-a),b);
                v[j].hi=up(Z(z.hi)*(b-a),b);
                for(int e=1;z.n<=Y/p;e++) {
                    z.n*=p;
                    I u=e==1?a*(p-1):1, d=e==1?b*p:p;
                    z.lo=down(Z(z.lo)*u,d);
                    z.hi=up(Z(z.hi)*u,d);
                    v.push_back(z);
                }
            }
        }
        unordered_map<int,int> index;
        for(int i=0;i<int(v.size());i++) {
            bool fresh=index.emplace(v[i].n,i).second;
            assert(fresh);
        }
        for(int p:primes) {
            if(p>=q) break;
            for(int i=0;i<int(v.size());i++) if(v[i].n%p==0) {
                int j=index.at(v[i].n/p);
                assert(j<i);
                edges.emplace_back(i,j);
            }
        }
    }
};
I excess(int q,int prior) {
    int D=int((L<<min(5,prior))/q);
    assert(D<int(m.size()));
    I A=1;
    while(A*q*q<=L) A*=q;
    I B=40*A;
    vector<I> a(D+1);
    for(int d=1;d<=D;d++) if(lp[d]<q) {
        for(I v=q;Z(v)*m[d].b<=Z(L)*m[d].a;v*=q) {
            assert(A*q%v==0);
            if(prime(2LL*d*v+1)) a[d]+=h(q)*(A*q/v);
        }
    }
    I T=(h(q)-20)*A*q;
    if(accumulate(a.begin(),a.end(),I(0))<=T) return 0;
    // Give these labels free hits everywhere, reducing the threshold.
    if(q>=100) for(int d=1;d<=min(D,50);d++) {
        T-=a[d];
        a[d]=0;
    }
    assert(T>0);
    const int Y=q<=73?150000000:q<=113?25000000:0;
    Grid grid(q,Y);
    const auto &v=grid.v;
    I best=INT64_MAX;
    for(int round=0;round<16;round++) {
        if(accumulate(a.begin(),a.end(),I(0))<=T) return 0;
        // Upper bound on the complete mixed moment, in units of B/S.
        vector<I> f(D+1);
        for(int d=1;d<=D;d++) if(a[d])
            f[d]=up(Z(S)*a[d]*m[d].a,Z(B)*m[d].b);
        for(int p:primes) {
            if(p>=q) break;
            for(int j=D/p;j;j--) f[j]+=f[j*p];
        }
        for(int j=1;j<=D;j++) if(f[j])
            f[j]=up(Z(f[j])*psi[j].a,psi[j].b);
        for(int p:primes) {
            if(p>=q) break;
            for(int j=1;j<=D/p;j++) f[j*p]+=f[j];
        }
        vector<I> u(v.size()),w(v.size());
        for(int i=0;i<int(v.size());i++) if(v[i].n<=D) u[i]=a[v[i].n];
        for(auto [i,j]:grid.edges) u[i]+=u[j];
        // Lower bounds on the two deductions. The second can be negative.
        for(int i=0;i<int(v.size());i++) if(u[i]) {
            I x=u[i],y=x-2*T;
            if(x>T) {
                u[i]=down(Z(v[i].lo)*y*y,Z(B)*x);
                w[i]=y>=0?down(Z(v[i].lo)*y,B):-up(-Z(v[i].hi)*y,B);
            } else u[i]=w[i]=down(Z(v[i].lo)*x,B);
        }
        for(auto it=grid.edges.rbegin();it!=grid.edges.rend();it++) {
            auto [i,j]=*it;
            u[j]+=u[i];
            w[j]+=w[i];
        }
        vector<I> du(D+1),dw(D+1);
        for(int i=0;i<int(v.size());i++) if(v[i].n<=D) {
            du[v[i].n]=u[i];
            dw[v[i].n]=w[i];
        }
        I bill=0;
        int removed=0;
        for(int d=1;d<=D;d++) if(a[d]) {
            I z=up(Z(f[d])*m[d].a,m[d].b);
            I share=up(Z(a[d])*(z-du[d]),4*T*q);
            I marginal=up(Z(a[d])*(z-dw[d]),2*T*q);
            bill+=max(I(0),share-fee);
            if(marginal<=fee) {
                a[d]=0;
                removed++;
            }
        }
        best=min(best,bill);
        if(!removed || !best) break;
    }
    return best;
}
int main() {
    init();
    I sum=0;
    int prior=0;
    for(int q:primes) {
        if(q>R) break;
        if(q<=7) continue;
        I z=excess(q,prior++);
        sum+=z;
        if(z) cout<<q<<" "<<z<<" "<<sum<<endl;
    }
    assert(prior==1225);
    cout<<"excess "<<sum<<" scale "<<S<<" fee "<<fee<<endl;
    cout<<"necessary "<<up(12*S/125-sum,fee)<<endl;
    assert(sum+12842*fee<12*S/125);
}
