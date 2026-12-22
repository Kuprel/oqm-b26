// Stationary point search in charge-conserving subspaces of complex forms.
// Bit i is orbital i.  A negative modulus denotes bitwise xor.
#include <algorithm>
#include <chrono>
#include <cmath>
#include <complex>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <random>
#include <unordered_map>
#include <vector>
using namespace std;
using Word=uint64_t;
using Z=complex<double>;
int wt(Word x){return __builtin_popcountll(x);}
double choose(int a,int b){double x=1;for(int i=1;i<=b;i++)x*=double(a+1-i)/i;return x;}
int charge(Word w,int g){
 if(g==1)return 0;
 int s=0;
 while(w){
  int i=__builtin_ctzll(w);
  // Opposite weights within each designated pair preserve the paired
  // example in the high-modulus sector. Small moduli use cyclic weights.
  if(g>=101){
     int v = (i/2+1)*17+41;
     int h= (v*v*v+157*v+14)%g;
     s+=(i%2?g-h:h);
   }else if(g<0)s^=i%(-g);else s+=i;
  w&=w-1;
 }
 return s%abs(g);
}
Word parity(Word a){
 a^=a>>1;a^=a>>2;a^=a>>4;a^=a>>8;a^=a>>16;a^=a>>32;
 return a>>1;
}
vector<Word> base(int d,int p,int g,int t){
 vector<Word> u;
 Word m=(Word(1)<<p)-1;
 while(m<(Word(1)<<d)){
  if(charge(m,g)==t)u.push_back(m);
  Word r=m&-m,n=m+r;
  m=n+(((m^n)/r)>>2);
 }
 return u;
}
struct Entry{int a,b,c;};
double sq(const vector<Z>& x){double r=0;for(auto v:x)r+=norm(v);return r;}
void scale(vector<Z>& x){auto a=sqrt(sq(x));if(a>0)for(auto&v:x)v/=a;}
int main(int argc,char** argv){
 if(argc<8)return 1;
 int d=stoi(argv[1]),p=stoi(argv[2]),q=stoi(argv[3]),g=stoi(argv[4]),u=stoi(argv[5]),v=stoi(argv[6]),starts=stoi(argv[7]);
 if(d>=62 || !(p>0 && q>0 && p+q<d) || !g)return 1;
 int a=p/2,b=q/2,c=(d-p-q)/2;
 double bound=choose(a+b,a)*choose(a+c,a)/choose(a+b+c,a);
 auto A=base(d,p,g,u),B=base(d,q,g,v);
 cout<<setprecision(15)<<"test "<<d<<" "<<p<<" "<<q<<" "<<g<<" "<<u<<" "<<v<<" "<<bound<<" "<<A.size()<<" "<<B.size()<<endl;
 if(A.size()*B.size()>220000000){cout<<"large"<<endl;return 0;}
 vector<Entry> T;unordered_map<Word,int> out;
 size_t sz=0;
 for(auto a:A)for(auto b:B)if(!(a&b))sz++;
 const char *limit=getenv("B26_SECTOR_LIMIT");
 auto max_entries=limit?stoull(limit):16000000ULL;
 if(sz>max_entries){cout<<"large2 "<<sz<<endl;return 0;}
 T.reserve(sz);
 for(int i=0;i<(int)A.size();i++){
  Word W=parity(A[i]);
  for(int j=0;j<(int)B.size();j++)if(!(A[i]&B[j])){
    auto w=A[i]|B[j];
    int c=out.emplace(w,int(out.size())).first->second;
    T.push_back({i,wt(W&B[j])%2?~j:j,c});
  }
 }
 if(!sz)return 0;
 cout<<"matrix "<<sz<<" "<<out.size()<<endl;
 mt19937_64 rng(542+49152*d+97*p+83*q+u*7+v);
 normal_distribution<double> N;
 vector<Z>x(A.size()),y(B.size()),z(out.size());
 int steps=argc>=9?stoi(argv[8]):160;
 for(int k=0;k<starts;k++){
  for(auto&w:x)w=Z(N(rng),k%2?N(rng):0);
  for(auto&w:y)w=Z(N(rng),k%2?N(rng):0);
  if(k%4>=2 && A==B)y=x;
  scale(x);scale(y);
  double val=0,old=0;int h=0;
  for(;h<steps;h++){
    fill(z.begin(),z.end(),Z{});
    for(auto [i,j,c]:T)z[c]+=x[i]*(j<0?-y[~j]:y[j]);
    val=sq(z);
    if(val>bound+1e-8){
      cout<<"VIOLATION "<<val<<endl;
      ofstream f("witness_sector_"+to_string(d)+"_"+to_string(p)+"_"+to_string(q)+".txt");
      f<<setprecision(17);
      for(int i=0;i<x.size();i++)f<<"x "<<A[i]<<" "<<x[i].real()<<" "<<x[i].imag()<<"\n";
      for(int i=0;i<y.size();i++)f<<"y "<<B[i]<<" "<<y[i].real()<<" "<<y[i].imag()<<"\n";
      return 2;
    }
    if(abs(val-old)<2e-12*val || val==0)break;
    old=val;
    fill(x.begin(),x.end(),Z{});
    for(auto [i,j,c]:T)x[i]+=z[c]*conj(j<0?-y[~j]:y[j]);
    scale(x);
    fill(y.begin(),y.end(),Z{});
    for(auto [i,j,c]:T){auto a=z[c]*conj(x[i]);if(j<0)y[~j]-=a;else y[j]+=a;}
    scale(y);
  }
  vector<double> xx(d),yy(d);
  for(int i=0;i<x.size();i++)for(int r=0;r<d;r++)if(A[i]>>r&1)xx[r]+=norm(x[i]);
  for(int i=0;i<y.size();i++)for(int r=0;r<d;r++)if(B[i]>>r&1)yy[r]+=norm(y[i]);
  cout<<"sol "<<h<<" "<<k<<" "<<val<<" "<<val/bound<<" "<<*min_element(xx.begin(),xx.end())<<" "<<*max_element(xx.begin(),xx.end())<<" "<<*min_element(yy.begin(),yy.end())<<" "<<*max_element(yy.begin(),yy.end())<<endl;
 }
}
