// Independent computation of B_k and U_k (k = 4..7) for "How often is a descent statistic odd?", formula (3.1).
// Arrangement differs from descents.cc: orbits are taken on the upper side, the lower side is grouped by its set of active targets,
// one elimination serves a whole group. Exact 128-bit integers. g++ -O2 -std=c++20 -pthread half.cc -o half; ./half K
#include <bits/stdc++.h>
#include <thread>
using namespace std; typedef unsigned long long u; typedef __int128 I;
static string str(I x){ if(x<0) return "-"+str(-x); string s; do{ s+=char('0'+(int)(x%10)); x/=10; }while(x); reverse(s.begin(),s.end()); return s; }
struct Fn{ u w; int inactive; };                       // support as bits over the list "small", number of inactive sites
int main(int c,char**v){
  int k=atoi(v[1]), r=k/2, R=k-r, full=(1<<k)-1; auto pc=[](u x){return __builtin_popcountll(x);};
  vector<int> small; for(int s=0;s<k;s++) for(int x=0;x<=full;x++) if(pc(x)==s) small.push_back(x);
  auto upto=[&](int s){ int n=0; for(int x:small) if(pc(x)<=s) n++; return n; };
  auto functions=[&](int top){ vector<Fn> cur{{1,0}}; int n=upto(top);   // all w on sets of size <= top, w(empty)=1
    for(int i=1;i<n;i++){ u sub=0; for(int j=0;j<i;j++) if((small[j]&small[i])==small[j]) sub|=1ull<<j; vector<Fn> nx; nx.reserve(cur.size()*2);
      for(auto f:cur){ if(pc(f.w&sub)&1){ nx.push_back(f); nx.push_back({f.w|1ull<<i,f.inactive}); } else nx.push_back({f.w,f.inactive+1}); } cur.swap(nx);} return cur; };
  vector<Fn> lo=functions(r-1), up=functions(R-2); int nl=upto(r-1), nu=upto(R-2);
  vector<int> top, targ; for(int x=0;x<=full;x++){ if(pc(x)==R-1) top.push_back(x); if(pc(x)==r) targ.push_back(x); } int nt=top.size(), N=targ.size();
  // lower side: z = active targets, a = parity against top sets, b = parity against small upper sets
  vector<u> zc(nl,0),ac(nl,0),bc(nl,0); for(int j=0;j<nl;j++){ for(int i=0;i<N;i++) if((small[j]&targ[i])==small[j]) zc[j]|=1ull<<i; for(int i=0;i<nt;i++) if(!(small[j]&top[i])) ac[j]|=1ull<<i; for(int i=0;i<nu;i++) if(!(small[j]&small[i])) bc[j]|=1ull<<i; }
  struct L{ u z,a,b; int q; }; vector<L> low; low.reserve(lo.size()); for(auto f:lo){ L l{0,0,0,f.inactive}; for(u w=f.w;w;w&=w-1){ int j=__builtin_ctzll(w); l.z^=zc[j]; l.a^=ac[j]; l.b^=bc[j]; } low.push_back(l); }
  sort(low.begin(),low.end(),[](const L&x,const L&y){return x.z<y.z;}); vector<size_t> gr; for(size_t i=0;i<low.size();i++) if(!i||low[i].z!=low[i-1].z) gr.push_back(i); gr.push_back(low.size());
  // upper side: orbits under the symmetric group
  vector<vector<int>> perm; { vector<int> p(k); iota(p.begin(),p.end(),0); map<int,int> id; for(int i=0;i<nu;i++) id[small[i]]=i; do{ vector<int> t(nu); for(int i=0;i<nu;i++){ int y=0; for(int e=0;e<k;e++) if(small[i]>>e&1) y|=1<<p[e]; t[i]=id[y]; } perm.push_back(t);}while(next_permutation(p.begin(),p.end())); }
  sort(up.begin(),up.end(),[](const Fn&x,const Fn&y){return x.w<y.w;}); vector<char> seen(up.size(),0); vector<pair<Fn,long>> orb;
  for(size_t i=0;i<up.size();i++) if(!seen[i]){ long n=0; for(auto&t:perm){ u w=0; for(u x=up[i].w;x;x&=x-1) w|=1ull<<t[__builtin_ctzll(x)]; size_t q=lower_bound(up.begin(),up.end(),w,[](const Fn&a,u b){return a.w<b;})-up.begin(); if(!seen[q]){seen[q]=1;n++;} } orb.push_back({up[i],n}); }
  int T=max(1u,thread::hardware_concurrency()); vector<I> B(T,0),U(T,0); atomic<size_t> next{0}; vector<thread> th;
  for(int h=0;h<T;h++) th.emplace_back([&,h]{ I bs=0,us=0; for(size_t o;(o=next++)<orb.size();){ auto [f,n]=orb[o]; u A=0; for(int i=0;i<nt;i++){ int s=0; for(int j=0;j<nu;j++) if((f.w>>j&1)&&(small[j]&top[i])==small[j]) s^=1; if(s) A|=1ull<<i; }
      int act=pc(A); vector<u> row(N); const u one=1ull<<63; for(int i=0;i<N;i++){ int X=full^targ[i]; u x=0; int s=0; for(int j=0;j<nt;j++) if((top[j]&X)==top[j]) x|=1ull<<j; for(int j=0;j<nu;j++) if((f.w>>j&1)&&(small[j]&X)==small[j]) s^=1; row[i]=(x&A)|(s?one:0); }
      for(size_t g=0;g+1<gr.size();g++){ u red[64]; int p[64],rk=0; bool ok=true; for(u z=low[gr[g]].z;z;z&=z-1){ u x=row[__builtin_ctzll(z)]; for(int e=0;e<rk;e++) if(x>>p[e]&1) x^=red[e]; if(!(x&~one)){ if(x){ok=false;break;} continue; } p[rk]=__builtin_ctzll(x); red[rk++]=x; }
        if(!ok) continue; int base=f.inactive+(nt-act)+(act-rk);
        for(size_t i=gr[g];i<gr[g+1];i++){ I t=(I)n<<(base+low[i].q); us+=t; u x=low[i].a&A; for(int e=0;e<rk;e++) if(x>>p[e]&1) x^=red[e]; if(x&~one) continue; bs+=((x?1:0)^(pc(low[i].b&f.w)&1))?-t:t; } } } B[h]=bs;U[h]=us; });
  for(auto&t:th) t.join(); I b=0,s=0; for(int h=0;h<T;h++){ b+=B[h]; s+=U[h]; } int e=(1<<k)-2-N; int eb=e,es=e; while(b&&!(b&1)){b>>=1;eb--;} while(s&&!(s&1)){s>>=1;es--;}
  printf("k %d lower %zu groups %zu upper %zu orbits %zu B = %s/2^%d U = %s/2^%d = %.8f\n",k,low.size(),gr.size()-1,up.size(),orb.size(),str(b).c_str(),eb,str(s).c_str(),es,(double)s/pow(2.0,es)); }
