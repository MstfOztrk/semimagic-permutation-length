#include <algorithm>
#include <cassert>
#include <iostream>
#include <queue>
#include <vector>
using namespace std;
int main(){for(int n=1;n<=4;n++){
 int d=(n-1)*(n-1)+1,N=1;vector<int> w(d,1);for(int j=0;j<d;j++){w[j]=N;N*=3;}
 vector<int> p(n);for(int i=0;i<n;i++)p[i]=i;vector<vector<int>> gen;
 do{vector<int> g(d);g[d-1]=1;for(int i=0;i<n-1;i++)if(p[i]<n-1)g[i*(n-1)+p[i]]=1;gen.push_back(g);for(int& x:g)x*=2;gen.push_back(g);}while(next_permutation(p.begin(),p.end()));
 vector<int> dist(N,-1);queue<int> q;q.push(0);dist[0]=0;int seen=1,diam=0;vector<int> digits(d);while(!q.empty()){int x=q.front();q.pop();for(int i=0;i<d;i++)digits[i]=(x/w[i])%3;for(auto& g:gen){int y=0;for(int i=0;i<d;i++)y+=((digits[i]+g[i])%3)*w[i];if(dist[y]<0){dist[y]=dist[x]+1;diam=max(diam,dist[y]);q.push(y);seen++;}}}assert(seen==N);vector<int> hist(diam+1);for(int k:dist)hist[k]++;cout<<n<<" count="<<N<<" diameter="<<diam<<" histogram=";for(int k:hist)cout<<k<<",";cout<<"\n";}}
