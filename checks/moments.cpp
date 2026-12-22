// Exact simplex moments.  See the divided powers recurrence in the article.
#include <cstdint>
#include <cstdlib>
#include <vector>
#include <iostream>
#include <unordered_map>
#include <stdexcept>
#include <algorithm>
#include <gmpxx.h>
using Key = std::uint64_t;
struct Link { unsigned lower, copies; };
struct Node {unsigned start, used;};
struct Matrix {
  std::vector<Node> nodes;
  std::vector<Link> links;
  std::unordered_map<Key, unsigned> index;
  std::vector<int> part;
  std::vector<unsigned> end;
  Key key(int skip=-1) const {
    // One bit for each nonempty prefix sum of the sorted parts.
    Key r=0;
    int pos=0;
    for(int i=0;i<int(part.size());++i) if(i!=skip){
      pos+=part[i];
      r|=Key{1}<<(pos-1);
    }
    return r;
  }
  void add(int remaining, int lo) {
    if(!remaining) {
      auto i=index.emplace(key(),unsigned(nodes.size()));
      if(!i.second)throw std::logic_error("partition repetition");
      nodes.push_back({unsigned(links.size()), unsigned(part.size())});
      for(int j=0; j<int(part.size());) {
        int z=j+1;
        while(z<int(part.size()) && part[z]==part[j])++z;
        links.push_back({index.at(key(j)),unsigned(z-j)});
        j=z;
      }
    }
    for(int s=lo;s<=remaining;++s){
      part.push_back(s);add(remaining-s,s);part.pop_back();
    }
  }
  explicit Matrix(int n){
    for(int a=0;a<=n;++a){add(a,1);end.push_back(unsigned(nodes.size()));}
    index.clear();
    nodes.push_back({unsigned(links.size()),0});
  }
  void moments(unsigned k)const {
    std::vector<mpz_class> b(end.back());
    b[0]=1;
    std::cout<<1<<'\n';
    for(unsigned n=1;n<end.size();++n){
      // Drop selected exponent, keeping the multiplicity of the choice.
      for(unsigned j=0;j<end[n-1];j++){
        for(unsigned t=nodes[j].start;t<nodes[j+1].start;t++){
          const auto &e=links[t];
          b[e.lower]+=b[j]*e.copies;
        }
        b[j]*=k-nodes[j].used;
      }
      // Restore selected exponent. Pass in descending order of total size.
      mpz_class value=0;
      for(unsigned j=end[n];j-->0;){
        for(unsigned t=nodes[j].start;t<nodes[j+1].start;t++)
          b[j]+=b[links[t].lower];
        value+=b[j];
      }
      std::cout<<value<<'\n';
    }
  }
};
int main(int argc,char**argv){
  if(argc!=3)return 1;
  int k=std::atoi(argv[1]), n=std::atoi(argv[2]);
  if(n<1||n>53||k<n)return 2;
  Matrix(n).moments(unsigned(k));
}
