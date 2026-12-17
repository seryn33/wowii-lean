
// Independent recomputation by Grok Bot: graphs rebuilt from the Lean adjacency lists.
#include <cstdio>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <string>
using namespace std;
struct G { int n; vector<uint64_t> nb; vector<int> deg; };
G make(int n){ G g; g.n=n; g.nb.assign(n,0); g.deg.assign(n,0); return g; }
void E(G&g,int a,int b){ if(a==b||((g.nb[a]>>b)&1)) return; g.nb[a]|=1ULL<<b; g.nb[b]|=1ULL<<a; g.deg[a]++; g.deg[b]++; }
bool connected(G&g){ uint64_t seen=1, frontier=1; while(frontier){ uint64_t nx=0; for(int i=0;i<g.n;i++) if((frontier>>i)&1) nx|=g.nb[i]; nx&=~seen; seen|=nx; frontier=nx;} return seen==((1ULL<<g.n)-1); }
// 2-domination number by exhaustive enumeration of all subsets (bitmasks)
int gamma2(G&g){ int n=g.n; uint64_t full=(1ULL<<n)-1; int best=n+1;
  for(uint64_t S=0;S<=full;S++){ int c=__builtin_popcountll(S); if(c>=best) continue; bool ok=true;
    for(int v=0;v<n&&ok;v++){ if((S>>v)&1) continue; uint64_t h=g.nb[v]&S; if(__builtin_popcountll(h)<2) ok=false; }
    if(ok) best=c; }
  return best; }
// maximum matching by exhaustive search over edges
int muRec(const vector<pair<int,int>>&ed,int i,uint64_t used,int k){ int best=k; for(size_t j=i;j<ed.size();j++){ uint64_t m=(1ULL<<ed[j].first)|(1ULL<<ed[j].second); if(!(used&m)) best=max(best,muRec(ed,j+1,used|m,k+1)); } return best; }
int matching(G&g,uint64_t keep){ vector<pair<int,int>> ed; for(int a=0;a<g.n;a++) for(int b=a+1;b<g.n;b++) if(((keep>>a)&1)&&((keep>>b)&1)&&((g.nb[a]>>b)&1)) ed.push_back({a,b});
  return muRec(ed,0,~keep,0); }
uint64_t openN(G&g,uint64_t S){ uint64_t r=0; for(int u=0;u<g.n;u++) if((S>>u)&1) r|=g.nb[u]; return r; }
int indepNumInduced(G&g,uint64_t S){ // max independent set inside S
  vector<int> vs; for(int i=0;i<g.n;i++) if((S>>i)&1) vs.push_back(i); int m=vs.size(), best=0;
  for(uint32_t T=0;T<(1u<<m);T++){ bool ok=true; for(int a=0;a<m&&ok;a++) if((T>>a)&1) for(int b=a+1;b<m;b++) if((T>>b)&1) if((g.nb[vs[a]]>>vs[b])&1){ok=false;break;} if(ok) best=max(best,__builtin_popcount(T)); }
  return best; }
int main(){
  // 392f, r=3
  { int r=3; G g=make(4+9*r);
    // left vertices: idx = 2*i + a, i in {0,1} (bool), a in {0,1}; hub a=1, leaf a=0
    for(int i=0;i<2;i++) E(g,2*i+0,2*i+1);
    auto P=[&](int i,int x){return 4+9*i+x;};
    vector<vector<int>> row={{1,2,5},{0,3,4},{0,3,4},{1,2,5},{1,2,6},{0,3,7},{4,8},{5,8},{6,7}};
    for(int i=0;i<r;i++){ for(int x=0;x<9;x++) for(int y:row[x]) E(g,P(i,x),P(i,y)); E(g,P(i,8),2*0+1); E(g,P(i,8),2*1+1);}    
    int n=g.n; uint64_t full=(1ULL<<n)-1;
    int md=*min_element(g.deg.begin(),g.deg.end());
    uint64_t Ad=0,A2=0; for(int v=0;v<n;v++){ if(g.deg[v]==md) Ad|=1ULL<<v; if(g.deg[v]==2) A2|=1ULL<<v; }
    uint64_t NAd=openN(g,Ad), NA2=openN(g,A2);
    int X=0; for(int v=0;v<n;v++) if(__builtin_popcountll(g.nb[v]&NAd)==1) X++;
    int g2=gamma2(g), mu=matching(g,full), mu2=matching(g,NA2);
    printf("392f n=%d connected=%d mindeg=%d |Ad|=%d gamma2=%d mu=%d mu(N(A2))=%d |X|=%d rhs=%d -> %s\n", n, connected(g), md, __builtin_popcountll(Ad), g2, mu, mu2, X, mu+mu2+X, g2>mu+mu2+X?"VIOLATION":"holds");
    printf("   degrees:"); for(int v=0;v<n;v++) printf(" %d", g.deg[v]); printf("\n");
  }
  // 395a
  { vector<vector<int>> row={{1,2,5},{0,3,4},{0,3,4},{1,2,5},{1,2,6},{0,3,7},{4,8},{5,8},{6,7,18},{10,11,14},{9,12,13},{9,12,13},{10,11,14},{10,11,15},{9,12,16},{13,17},{14,17},{15,16,18},{8,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32},{18},{18},{18},{18},{18},{18},{18},{18},{18},{18},{18},{18},{18},{18}};
    int n=33; G g=make(n); for(int x=0;x<n;x++) for(int y:row[x]) E(g,x,y);
    uint64_t full=(1ULL<<n)-1;
    int md=*min_element(g.deg.begin(),g.deg.end());
    uint64_t Ad=0,A2=0; for(int v=0;v<n;v++){ if(g.deg[v]==md) Ad|=1ULL<<v; if(g.deg[v]==2) A2|=1ULL<<v; }
    vector<int> f(n+20,0); for(int v=0;v<n;v++) f[g.deg[v]]++;
    int bestd=-1; for(int d=0; d<n+20; d++) if(f[d]>0 && (bestd<0 || f[d]>f[bestd] || (f[d]==f[bestd] && d<bestd))) bestd=d;
    int M=0; for(int v=0;v<n;v++) if(g.deg[v]==bestd) M++;
    uint64_t NA2=openN(g,A2);
    int g2=gamma2(g), mu1=matching(g,full&~Ad), mu2=matching(g,NA2);
    printf("395a n=%d connected=%d mindeg=%d mode degree=%d |M|=%d gamma2=%d mu(V-Ad)=%d mu(N(A2))=%d rhs=%d -> %s\n", n, connected(g), md, bestd, M, g2, mu1, mu2, M+mu1+mu2, g2>M+mu1+mu2?"VIOLATION":"holds");
    printf("   degrees:"); for(int v=0;v<n;v++) printf(" %d", g.deg[v]); printf("\n");
  }
  // 399c
  { vector<vector<int>> row={{2,3,4,5,6,7,12},{2,3,4,5,6,7},{0,1,4,5,8,9},{0,1,4,5,8,9},{0,1,2,3,10,11},{0,1,2,3,10,11},{0,1},{0,1},{2,3},{2,3},{4,5},{4,5},{0}};
    int n=13; G g=make(n); for(int x=0;x<n;x++) for(int y:row[x]) E(g,x,y);
    vector<int> d=g.deg; sort(d.begin(),d.end());
    int WP=0; for(int k=1;k<=n;k++) if(k+d[k-1]<=n) WP=max(WP,k);
    vector<int> loc(n); for(int v=0;v<n;v++) loc[v]=indepNumInduced(g,g.nb[v]);
    int mn=*min_element(loc.begin(),loc.end()); int M=0; for(int v=0;v<n;v++) if(loc[v]==mn) M++;
    int g2=gamma2(g);
    double rhs=2.0/3.0*WP+2*M;
    printf("399c n=%d connected=%d WP=%d |M|=%d gamma2=%d rhs=%.4f -> %s\n", n, connected(g), WP, M, g2, rhs, g2>rhs?"VIOLATION":"holds");
    printf("   degrees:"); for(int v=0;v<n;v++) printf(" %d", g.deg[v]); printf("  local indep:"); for(int v=0;v<n;v++) printf(" %d", loc[v]); printf("\n");
  }
}
