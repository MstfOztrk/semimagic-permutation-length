// Exhaustive BFS on the additive group of semimagic matrices modulo m.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
uint32_t power(int m,int d){uint32_t x=1; while(d--)x*=m;return x;}
int main(int argc,char**argv){int n=argc>1?stoi(argv[1]):4,m=argc>2?stoi(argv[2]):3;assert(n>=1&&n<=4&&m>=2&&m<=5);int d=(n-1)*(n-1)+1, s=d/2; uint32_t L=power(m,s),H=power(m,d-s),N=L*H;
 vector<int> p(n);iota(p.begin(),p.end(),0);vector<vector<uint32_t>> low,high;
 do{for(int c=1;c<m;c++){vector<int> g(d);g.back()=c;for(int i=0;i<n-1;i++)if(p[i]<n-1)g[i*(n-1)+p[i]]=c;
 auto make=[&](int first,int count,uint32_t K){vector<uint32_t> v(K);for(uint32_t x=0;x<K;x++){uint32_t a=x,y=0,w=1;for(int j=0;j<count;j++){y+=((a%m+g[first+j])%m)*w;w*=m;a/=m;}v[x]=y;}return v;};low.push_back(make(0,s,L));high.push_back(make(s,d-s,H));}}while(next_permutation(p.begin(),p.end()));
 vector<uint8_t> dist(N,255);vector<uint32_t> queue;queue.reserve(N);dist[0]=0;queue.push_back(0);vector<uint64_t> hist(1,1);
 for(size_t i=0;i<queue.size();i++){uint32_t x=queue[i],a=x%L,b=x/L;int k=dist[x]+1;for(size_t j=0;j<low.size();j++){uint32_t y=low[j][a]+L*high[j][b];if(dist[y]==255){dist[y]=k;queue.push_back(y);if(hist.size()<=size_t(k))hist.resize(k+1);hist[k]++;}}}
 assert(queue.size()==N);cout<<"n="<<n<<" m="<<m<<" states="<<N<<" diameter="<<hist.size()-1<<" histogram=";for(auto x:hist)cout<<x<<",";cout<<endl;
 if(n==4&&m==5){uint32_t key=0,w=1;int A[4][4]={{4,4,4,3},{1,1,1,2},{1,1,1,2},{4,4,4,3}};for(int i=0;i<3;i++)for(int j=0;j<3;j++){key+=A[i][j]*w;w*=m;}key+=0*w;cout<<"previous example distance="<<int(dist[key])<<endl;}
}
