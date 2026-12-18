// Nine ordered points.  Compile with a C++17 compiler, for example
// c++ -O3 -std=c++17 convex.cpp -o convex && ./convex
// No input files and no solver libraries are used.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
constexpr int limit = 84;  // C(9,3)
using Set = std::bitset<limit>;
using Word = std::string;
using Words = std::vector<Word>;
using Pair = std::pair<int,int>;
using List = std::vector<Pair>;
using Order = std::array<Set, limit>;

void require(bool v) {
    if (!v) throw std::logic_error("certificate check failed");
}

// Subsets in colexicographic order, encoded by their binary masks.
// Restriction to any ordered subset preserves this order.
std::vector<int> subsets(int n, int k, int p=0) {
    std::vector<int> a;
    for (int t = 0; t < (1 << n); ++t)
        if (static_cast<int>(std::bitset<9>(t).count()) == k &&
            std::bitset<9>(t & ((1<<p)-1)).count() <= 2) a.push_back(t);
    return a;
}

struct Node { int child[2] = {-1,-1}; };

class Candidates {
    std::vector<Node> trie{Node{}};
    int deletions;
    std::vector<int> quads;
    Words result;

    // For each vertex v, prefix[v] is the node reached by the digits
    // already written on four-sets that avoid v.
    void visit(Word& w, std::array<int,9> prefix) {
        if (w.size() == quads.size()) {
            result.push_back(w);
            return;
        }
        int q = quads[w.size()];
        for (int d = 0; d <= (w.empty() ? 0 : 1); ++d) {
            auto p = prefix;
            bool ok = true;
            for (int v = 0; v < deletions; ++v) if ((q & (1 << v)) == 0) {
                p[v] = trie[p[v]].child[d];
                if (p[v] == -1) { ok = false; break; }
            }
            if (!ok) continue;
            w.push_back(static_cast<char>('0'+d));
            visit(w,p);
            w.pop_back();
        }
    }

public:
    // p=0 uses all deletions. Otherwise delete each point of the
    // initial p-block, leaving an initial block of size p-1.
    Candidates(int n, int p, const Words& previous) :
        deletions(p ? p : n), quads(subsets(n,4,p)) {
        for (const auto& w : previous) for (int flip : {0,1}) {
            require(w.size() == subsets(n-1,4,std::max(p-1,0)).size());
            int p = 0;
            for (char c : w) {
                int d = (c-'0') ^ flip;
                if (trie[p].child[d] == -1) {
                    trie[p].child[d] = static_cast<int>(trie.size());
                    trie.push_back(Node{});
                }
                p = trie[p].child[d];
            }
        }
    }
    Words generate() {
        Word w;
        visit(w,{});
        return result;
    }
};


// For p=4 at n=9 the first four vertices form the initial block.
// A strip is one triple a<b<c of that block and the five choices of d.
struct Strip {
    int abc;
    std::array<std::array<int,3>,5> entry; // abd, acd, bcd
    std::vector<int> signs;               // bit i records s(abc,4+i) positive
};

using Bounds = std::array<int,3>;
using Vec = std::vector<int>;
struct Relation {
    Order less, equal;
    int compare(int i, int j) const {
        if (less[i][j]) return 1;
        if (less[j][i]) return -1;
        if (equal[i][j]) return 0;
        return 2; // undetermined
    }
};

class Check {
    int n, p;
    bool full;
    Vec triples, quads;
    std::array<int,512> tripleId{}, quadId{};
    std::vector<std::array<int,4>> packet;
    std::vector<List> choices, live;
    Vec first, second;
    std::array<Strip,4> strips{};
    std::vector<Set> edgeStars;
    int size;

    int triple(int u, int v, int w) const {
        return tripleId[(1<<u)|(1<<v)|(1<<w)];
    }
    int quad(int u, int v, int w, int x) const {
        return quadId[(1<<u)|(1<<v)|(1<<w)|(1<<x)];
    }

    // s has at most one change on abcde, read in lexicographic order.
    void prepare(const Word& s) {
        int next = 0;
        for (int x : subsets(4,3)) {
            Strip& r = strips.at(next++);
            Vec z;
            for (int i=0; i<4; ++i) if (x & (1<<i)) z.push_back(i);
            int a=z[0], b=z[1], c=z[2];
            r.abc = triple(a,b,c);
            r.signs.clear();
            for (int d=4; d<=8; ++d)
                r.entry[d-4] = {triple(a,b,d),triple(a,c,d),triple(b,c,d)};
            for (int bits=0; bits<32; ++bits) {
                bool ok = true;
                for (int d=4; d<8; ++d) for (int e=d+1; e<=8; ++e) {
                    bool row[5] = {
                        bool((bits>>(d-4))&1), bool((bits>>(e-4))&1),
                        s[quad(a,b,d,e)]=='0', s[quad(a,c,d,e)]=='0',
                        s[quad(b,c,d,e)]=='0'
                    };
                    int changes=0;
                    for (int j=1; j<5; ++j) changes += row[j]!=row[j-1];
                    if (changes>1) ok=false;
                }
                if (ok) r.signs.push_back(bits);
            }
        }
    }

    // Tests only relations already forced. Forgetting undetermined
    // comparisons or allowing a different mask at a child is safe.
    bool consistent(const Relation& g) const {
        for (const Strip& r : strips) {
            int side[5]{};
            Bounds change[5];
            for (int j=0; j<5; ++j) {
                auto t=r.entry[j];
                for (int v : t) {
                    int k=g.compare(r.abc,v);
                    if (k==2) continue;
                    if (k==0 || (side[j] && side[j]!=k)) return false;
                    side[j]=k;
                }
                change[j]={g.compare(t[0],t[1]),g.compare(t[0],t[2]),g.compare(t[1],t[2])};
            }
            bool found=false;
            for (int bits : r.signs) {
                // z = sign(pi - K). At later d and smaller column
                // the sign cannot increase. If it was zero it must drop.
                Bounds upper{1,1,1};
                bool ok=true;
                for (int j=0; j<5 && ok; ++j) {
                    int sign=(bits>>j&1) ? 1 : -1;
                    if (side[j] && side[j]!=sign) {ok=false; break;}
                    for (int k=2; k>=0; --k) {
                        int val=change[j][k];
                        if (val==2) continue;
                        int z=sign*val;
                        if (z>upper[k]) {ok=false; break;}
                        if (z==0) z=-1;
                        for (int i=0; i<=k; ++i) upper[i]=std::min(upper[i],z);
                    }
                }
                if (ok) {found=true; break;}
            }
            if (!found) return false;
        }
        return true;
    }

    // Merge two incomparable classes. A strict predecessor of either
    // now precedes both and all their strict successors.
    bool merge(Relation& g, int a, int b) const {
        const Set eq = g.equal[a] | g.equal[b];
        const Set after = g.less[a] | g.less[b];
        if (full && eq.count()>=3)
            for (const auto& star : edgeStars) if ((eq & star).count()>2) return false;
        for (int i=0; i<size; ++i) {
            if (g.less[i][a] || g.less[i][b]) g.less[i] |= eq | after;
            else if (eq[i]) {g.equal[i]=eq; g.less[i]=after;}
        }
        return true;
    }
    bool branch(const Relation& g, Vec& todo, int left, bool extra) {
        if (full && left%10==0 && !consistent(g)) return false;
        if (left==0) {
            if (!full || extra) return true;
            return branch(g,second,static_cast<int>(second.size()),true);
        }
        int pos=-1, best=22;
        std::array<Pair,21> next{};
        for (int j=0; j<left; ++j) {
            std::array<Pair,21> moves{};
            int count=0;
            for (auto [a,b] : live[todo[j]]) {
                if (g.equal[a][b]) {
                    std::swap(todo[j],todo[left-1]);
                    bool ok=branch(g,todo,left-1,extra);
                    std::swap(todo[j],todo[left-1]);
                    return ok;
                }
                if (!g.less[a][b] && !g.less[b][a]) {
                    moves[count++]={a,b};
                    if (count>=best) break;
                }
            }
            if (count==0) return false;
            if (count<best) {pos=j; best=count; next=moves;}
        }
        require(pos>=0);
        std::swap(todo[pos],todo[left-1]);
        bool ok=false;
        for (int j=0; j<best && !ok; ++j) {
            auto [a,b]=next[j];
            Relation child=g;
            if (merge(child,a,b)) ok=branch(child,todo,left-1,extra);
        }
        std::swap(todo[pos],todo[left-1]);
        return ok;
    }

public:
    Check(int n_, int p_) : n(n_), p(p_), full(n==9 && p==4),
        triples(subsets(n,3)), quads(subsets(n,4,p)), size(static_cast<int>(triples.size())) {
        require(size<=limit);
        for (int i=0; i<size; ++i) tripleId[triples[i]]=i;
        for (int q : quads) {
            quadId[q]=static_cast<int>(packet.size());
            std::array<int,4> a{};
            int k=0;
            for (int i=0; i<size; ++i) if ((triples[i]&q)==triples[i]) a.at(k++)=i;
            require(k==4);
            packet.push_back(a);
        }
        for (int e : subsets(n,2)) {
            Set bits;
            for (int i=0; i<size; ++i) if ((triples[i]&e)==e) bits.set(i);
            edgeStars.push_back(bits);
        }
        const int initial=(1<<p)-1;
        for (int f : subsets(n,5)) {
            int h=static_cast<int>(std::bitset<9>(f&initial).count());
            if (h>2 && (!full || h>3)) continue;
            List v;
            for (int i=0; i<size; ++i) if ((triples[i]&f)==triples[i])
                for (int j=0; j<i; ++j) if ((triples[j]&f)==triples[j]) {
                    int u=triples[i]|triples[j];
                    if (u==f || (h==3 && (u&initial)==(f&initial)
                           && (triples[i]&~initial) && (triples[j]&~initial)))
                        v.emplace_back(j,i);
                }
            require(v.size()==(h==3 ? 21u : 15u));
            (h==3 ? second : first).push_back(static_cast<int>(choices.size()));
            choices.push_back(v);
        }
    }
    bool high(const Word& s) const {
        if (!full) return true;
        char c=s[quad(0,3,4,8)];
        auto uniform=[&](int b) {
            for (int j=4; j<=7; ++j) if (s[quad(0,b,j,8)]!=c) return false;
            return true;
        };
        return uniform(3) && (uniform(1)||uniform(2));
    }
    bool possible(const Word& s) {
        Relation g{};
        require(s.size()==packet.size());
        for (std::size_t i=0; i<s.size(); ++i) {
            auto a=packet[i];
            if (s[i]=='1') std::reverse(a.begin(),a.end());
            for (int k=1; k<4; ++k) g.less[a[k-1]].set(a[k]);
        }
        for (int i=0; i<size; ++i) for (int j=0; j<size; ++j)
            if (g.less[j][i]) g.less[j]|=g.less[i];
        for (int i=0; i<size; ++i) {
            if (g.less[i][i]) return false;
            g.equal[i].set(i);
        }
        live.clear();
        for (const auto& group : choices) {
            live.emplace_back();
            for (auto [a,b] : group)
                if (!g.less[a][b] && !g.less[b][a]) live.back().emplace_back(a,b);
            if (live.back().empty()) return false;
        }
        if (full) prepare(s);
        return branch(g,first,static_cast<int>(first.size()),false);
    }
};
} // namespace

Words stage(int n, int p, const Words& previous, int residue=0, int parts=1) {
    Words candidates=Candidates(n,p,previous).generate();
    Check checker(n,p);
    Words kept;
    int passed=0, selected=0;
    for (const auto& s : candidates) {
        if (!checker.high(s)) continue;
        if (passed++%parts!=residue) continue;
        ++selected;
        if (checker.possible(s)) kept.push_back(s);
    }
    std::cout<<n<<' '<<p<<' '<<candidates.size()<<' '<<passed<<' '<<selected<<' '<<kept.size()<<std::endl;
    return kept;
}

int main(int argc, char** argv) {
    // Without arguments both tests are run. "A" and "B" select the
    // two last columns separately. "B r m" checks only residue r mod m.
    std::string task = argc>1 ? argv[1] : "AB";
    int residue=0, parts=1;
    if (argc==4) {residue=std::stoi(argv[2]); parts=std::stoi(argv[3]);}
    require(argc<=2 || (argc==4 && task=="B"));
    require(task=="AB" || task=="A" || task=="B");
    require(0<=residue && residue<parts);
    Words prev{"0"};
    std::cout<<"n p candidates filtered tested surviving"<<std::endl;
    for (int n=5; n<=7; ++n) prev=stage(n,0,prev);
    if (task!="B") {
        Words x=stage(8,0,prev);
        require(stage(9,3,x).empty());
    }
    if (task!="A") {
        Words x=stage(8,3,prev);
        require(stage(9,4,x,residue,parts).empty());
    }
    if (argc==1) std::cout<<"PASS: no avoiding configuration."<<std::endl;
    else std::cout<<"PASS: requested part only."<<std::endl;
}

