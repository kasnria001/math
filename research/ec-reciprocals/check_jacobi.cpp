// Verify two finite certificates, independently of the linear system solvers.
// g++ -std=c++17 -O3 check_jacobi.cpp -o /tmp/check_jacobi && /tmp/check_jacobi
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>

using namespace std;
using Z = int64_t;
Z power(Z a, int j, Z modulus) {
    Z r = 1;
    while (j--) r = r*a % modulus;
    return (r+modulus)%modulus;
}

// The four-axis positive certificate. In each row (R,S,w), the weight is
// applied at the signed sum S exactly. S<0 has zero weight.
namespace positive {
constexpr int p=13, h=4, degree=48, limit=290, width=2*limit+1;
constexpr Z modulus=28561;
struct Cell { int R, S; Z w; };
vector<Cell> cells;
Z powers[35][degree+1];
using Grid = vector<vector<Z>>;
int tests=0;

void extend(int n, int left, int lo, int t, const Grid& cur) {
    if (n==1) {
        t+=(left-1)/p;
        Z total=0;
        for (auto c:cells) {
            Z sum=0;
            for (int k=-17;k<=17;k++) {
                if (k*k>c.R) continue;
                sum+=powers[k+17][left]*cur[c.R-k*k][limit+c.S-k];
            }
            total=(total+(sum%modulus)*c.w)%modulus;
        }
        // For the equal tuple all four entries are 12. The last entry
        // can be 12 only in that case, by the increasing order and sum.
        assert(t<h);
        Z divisor=p;
        for (int i=0;i<t;i++) divisor*=p;
        assert((total-(left==12)) % divisor==0);
        tests++;
        return;
    }
    for(int j=lo;j*n<=left;j++) {
        Grid next(limit+1,vector<Z>(width));
        for(int R=0;R<=limit;R++) {
            for(int S=-34;S<=34;S++) {
                Z v=cur[R][limit+S];
                if (!v) continue;
                for(int k=-17;k<=17;k++) {
                    if(R+k*k>limit) continue;
                    next[R+k*k][limit+S+k]+=v*powers[k+17][j];
                }
            }
        }
        for(auto& row:next) for(auto& v:row) v%=modulus;
        extend(n-1,left-j,j,t+(j-1)/p,next);
    }
}

void run() {
    ifstream in("four_axes.txt");
    assert(in);
    Cell c;
    while(in>>c.R>>c.S>>c.w) {
        assert(0<=c.R && c.R<=limit && 0<=c.S && c.S<=34 && 0<c.w && c.w<modulus);
        cells.push_back(c);
    }
    assert(in.eof() && cells.size()==632);
    for(int k=-17;k<=17;k++)
        for(int j=0;j<=degree;j++) powers[k+17][j]=power(k,j,modulus);
    Grid z(limit+1,vector<Z>(width));
    z[0][limit]=1;
    extend(h,degree,1,0,z);
    assert(tests==816);
    cout<<"four axes, p=13: "<<cells.size()<<" weights, "<<tests<<" moment tests\n";
}
}

// For the obstruction use a univariate Kronecker encoding. Variables in
// order are E,G,C,B,A. A is recovered from the known weighted degree.
namespace negative {
constexpr Z modulus=161051;
constexpr int p=11, degree=50;
constexpr int E=1, G=26, C=13*G, B=17*C, positions=26*B;
using Poly = vector<pair<int,Z>>;
Poly P[degree+1];

Poly compact(const vector<Z>& v) {
    Poly f;
    for(int i=0;i<positions;i++) if(v[i]%modulus)
        f.emplace_back(i,(v[i]%modulus+modulus)%modulus);
    return f;
}

void build() {
    P[0]={{0,1}};
    for (int j=0;j<degree;j++) {
        vector<Z> v(positions);
        for(auto [i,x]:P[j]) {
            int b=i/B, c=i% B/C, g=i%C/G, e=i%G;
            int a=j-2*b-3*c-4*g-2*e;
            assert(a>=0);
            v[i]+=x;
            if (a) {
                v[i+B]-=a*x;
                v[i+E]-=a*x;
            }
            if(b) v[i-B+C]+=b*x;
            if(c) {
                v[i-C+2*B]+=6*c*x;
                v[i-C+G]-=c*x;
            }
        }
        P[j+1]=compact(v);
    }
}

// Coefficients in each product are accumulated in 64 bits. Each exponent
// has at most positions decompositions into two supported terms.
Poly multiply(const Poly& a, const Poly& b) {
    vector<Z> v(positions);
    for(auto [i,x]:a) for(auto [j,y]:b) {
        assert(i+j<positions);
        v[i+j]+=x*y;
    }
    return compact(v);
}

void run() {
    build();
    ifstream in("five_axes.txt");
    assert(in);
    vector<Z> f(positions);
    int count=0, first;
    Z target=0;
    while(in>>first) {
        int sum=0, t=0, last=0;
        Poly a=P[0];
        for(int h=0;h<5;h++) {
            int j=first;
            if(h) in>>j;
            assert(in && j>=1 && j>=last && sum+j<=degree);
            a=multiply(a,P[j]);
            last=j;
            sum+=j;
            t+=(j-1)/p;
        }
        Z w;
        in>>w;
        assert(in && 0<w && w<modulus && sum==degree && t<=4);
        if(first==10) target+=w;
        Z c=power(p,4-t,modulus)*w%modulus;
        for(auto [i,x]:a) f[i]=(f[i]+x*c)%modulus;
        count++;
    }
    assert(in.eof() && target%p);
    for(Z c:f) assert(!c);
    cout<<"five axes, p=11: "<<count<<" rows, target coefficient mod 11 = "<<target%p<<"\n";
}
}

int main() {
    positive::run();
    negative::run();
    cout<<"PASS\n";
}
