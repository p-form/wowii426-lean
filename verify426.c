#include <stdio.h>
#include <string.h>
/* Checks Graffiti.pc / WOWII Conjecture 426, i(G) <= n - gamma(G[N(M)]), on graphs read in graph6
   format from stdin (n > 3), where M is the set of maximum-degree vertices and N(M) the set of vertices
   adjacent to a vertex of M. Brute force over all vertex subsets; n <= 31.
   Usage:  cc -O2 -o verify426 verify426.c && geng -cq 9 | ./verify426   (geng is part of nauty) */
static int n; static unsigned adj[32];
static int pc(unsigned x){return __builtin_popcount(x);}
int main(){ char s[256]; long cnt=0,fail=0,eq=0;
 while(fgets(s,sizeof s,stdin)){ int len=strlen(s); while(len&&(s[len-1]=='\n'||s[len-1]=='\r'))s[--len]=0;
  n=s[0]-63; memset(adj,0,sizeof adj); int k=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++){ int b=(s[1+k/6]-63)>>(5-k%6)&1; k++; if(b){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
  if(n<=3) continue; cnt++;
  int D=0; for(int v=0;v<n;v++) if(pc(adj[v])>D) D=pc(adj[v]);
  unsigned M=0; for(int v=0;v<n;v++) if(pc(adj[v])==D) M|=1u<<v;
  unsigned NM=0; for(int v=0;v<n;v++) if(M>>v&1) NM|=adj[v];
  unsigned full=(1u<<n)-1; int iG=99, gam=99;
  for(unsigned S=0;S<=full;S++){ int p=pc(S);
    unsigned dom=S; int ind=1; for(int v=0;v<n;v++) if(S>>v&1){dom|=adj[v]; if(adj[v]&S) ind=0;}
    if(ind && dom==full && p<iG) iG=p;
    if((S&~NM)==0){ unsigned d2=S; for(int v=0;v<n;v++) if(S>>v&1) d2|=adj[v]&NM; if((d2&NM)==NM && p<gam) gam=p; }
  }
  if(iG > n-gam){fail++; if(fail<5) printf("FAIL %s i=%d gam=%d\n",s,iG,gam);}
  if(iG == n-gam) eq++;
 }
 printf("tested %ld fails %ld equality %ld\n",cnt,fail,eq); return 0;}
