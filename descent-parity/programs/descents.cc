// Computes B_k and U_k of "How often is a descent statistic odd?" by Theorem 3.1(a), for 4 <= k <= 7.
// From below, the functions w are taken up to permutations of K. From above, the sets of size
// greater than r+1 are enumerated and the bits of size r+1 are summed by linear algebra over F_2.
//
//   g++ -O3 -march=native -std=c++20 -o descents descents.cc
//   ./descents k part parts       for example  ./descents 6 0 1
//
// The work is divided into parts; add the results of all parts. A line "e t s" stands for the
// contribution t*2^e to B_k*2^bits and s*2^e to U_k*2^bits. k = 7 takes about 12 minutes of
// processor time and 400 MB of memory per part.
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 W; typedef unsigned long long u64; typedef __int128 I;
int k,r,R,F; vector<vector<int>> rk;
static inline int pc(W x){return __builtin_popcountll((u64)x)+__builtin_popcountll((u64)(x>>64));}
struct St{ W w; int mult; };
vector<W> below;
void gen(int top,vector<St>&out){ vector<int> s; for(int q=1;q<=top;q++) for(int v:rk[q]) s.push_back(v);
  function<void(size_t,W,int)> rec=[&](size_t i,W w,int mu){ if(i==s.size()){out.push_back({w,mu});return;}
    if(pc(w&below[s[i]])&1){rec(i+1,w,mu);rec(i+1,w|((W)1<<s[i]),mu);} else rec(i+1,w,mu+1);}; rec(0,1,0);}
int main(int c,char**v){ k=atoi(v[1]); int part=atoi(v[2]),parts=atoi(v[3]); r=k/2;R=k-r;F=1<<k; rk.resize(k+1); for(int x=0;x<F;x++) rk[__builtin_popcount(x)].push_back(x);
  below.assign(F,0); for(int x=0;x<F;x++) for(int u=0;u<F;u++) if(u!=x&&(u&x)==u) below[x]|=(W)1<<u;
  vector<St> A,B; gen(r-1,A); gen(R-2,B);
  auto lt=[](const St&x,const St&y){return x.w<y.w;}; sort(A.begin(),A.end(),lt);
  vector<vector<int>> P; {vector<int> p(k); iota(p.begin(),p.end(),0); do{vector<int> t(F); for(int x=0;x<F;x++){int y=0;for(int i=0;i<k;i++) if(x>>i&1) y|=1<<p[i]; t[x]=y;} P.push_back(t);}while(next_permutation(p.begin(),p.end()));}
  vector<char> done(A.size(),0); vector<pair<St,long>> O;
  for(size_t i=0;i<A.size();i++) if(!done[i]){ long n=0; int el[128],m=0; for(int x=0;x<F;x++) if(A[i].w>>x&1) el[m++]=x;
    for(auto&t:P){W w=0; for(int j=0;j<m;j++) w|=(W)1<<t[el[j]]; size_t q=lower_bound(A.begin(),A.end(),St{w,0},lt)-A.begin(); if(!done[q]){done[q]=1;n++;}} O.push_back({A[i],n}); }
  fprintf(stderr,"k=%d forward %zu orbits %zu reverse %zu\n",k,A.size(),O.size(),B.size());
  const auto&L=rk[R-1]; const auto&T=rk[R]; int nl=L.size(),nt=T.size(); // last reverse rank and reverse targets
  vector<u64> inc(nt,0); for(int i=0;i<nt;i++) for(int j=0;j<nl;j++) if((L[j]&T[i])==L[j]) inc[i]|=1ull<<j;
  vector<u64> act(B.size()),off(B.size()); for(size_t b=0;b<B.size();b++){ u64 a=0,o=0; for(int j=0;j<nl;j++) if(pc(B[b].w&below[L[j]])&1) a|=1ull<<j; for(int i=0;i<nt;i++) if(pc(B[b].w&below[T[i]])&1) o|=1ull<<i; act[b]=a;off[b]=o; }
  long bits=0; for(int x=1;x<F-1;x++) if(__builtin_popcount(x)!=r) bits++;
  long double sB=0; vector<I> tot(200,0),sur(200,0); // totals by power of two
  for(size_t q=part;q<O.size();q+=parts){ auto&[s,n]=O[q]; W nw=0; for(int t=0;t<F;t++) if(pc(s.w & (below[(F-1)^t]|((W)1<<((F-1)^t))))&1) nw|=(W)1<<t; // parity of u in supp w disjoint from t
    u64 lin=0; for(int j=0;j<nl;j++) if(nw>>L[j]&1) lin|=1ull<<j;
    int req[64],m=0; for(int i=0;i<nt;i++) if(pc(s.w&below[(F-1)^T[i]])&1) req[m++]=i;
    for(size_t b=0;b<B.size();b++){ u64 a=act[b],o=off[b]; const u64 one=1ull<<63; u64 row[64]; u64 piv[64]; int rank=0; bool ok=true;
      for(int e=0;e<m;e++){ u64 x=(inc[req[e]]&a)|((o>>req[e]&1)?one:0); for(int h=0;h<rank;h++) if(x&piv[h]) x^=row[h];
        u64 y=x&~one; if(!y){ if(x){ok=false;break;} continue;} piv[rank]=y&-y; row[rank++]=x; }
      if(!ok) continue; int d=__builtin_popcountll(a),e2=s.mult+B[b].mult+(nl-d)+(d-rank); sur[e2]+=n;
      u64 x=lin&a; for(int h=0;h<rank;h++) if(x&piv[h]) x^=row[h]; if(x&~one) continue;
      int sg=((x&one)?1:0)^(pc(nw&B[b].w)&1); tot[e2]+= sg?-(I)n:(I)n; } }
  // print exact numbers as  sum c_e 2^e / 2^bits
  printf("k %d bits %ld\n",k,bits); long double x=0,y=0; for(int e=0;e<200;e++) if(sur[e]||tot[e]){ printf("%d %lld %lld\n",e,(long long)tot[e],(long long)sur[e]); x+=ldexpl((long double)tot[e],e-bits); y+=ldexpl((long double)sur[e],e-bits);} printf("part B=%.12Lf U=%.12Lf\n",x,y); }
