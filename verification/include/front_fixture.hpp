#pragma once
namespace archivedfront {
using namespace three_wing;
struct Result {bool first_check,second_check;};
using Order=std::array<bool,7>;

// Extend from a known endpoint. A wire already obtained from the other end
// is checked against the new answer and is never replaced.
template<class F>
Result trace_record(Block A,Block B,const Order& order,F f) {
    std::array<std::optional<Word>,9> wire{};
    wire[0]=A.first; wire[1]=A.second; wire[7]=B.first; wire[8]=B.second;
    int lo=1,hi=7;
    std::array<bool,2> checks{};
    int count=0;
    std::array<int,7> rounds{};
    std::array<Word,8> addresses{},answers{};
    int used=0;
    for (bool from_left:order) {
        int i=from_left?lo++:hi--;
        int from=i+(from_left?-1:1),to=2*i-from;
        Word reply=f(i,wire[i].value());
        rounds[used++]=i; addresses[i]=wire[i].value(); answers[i]=reply;
        Word next=wire[from].value()^reply;
        if (wire[to]) checks.at(count++)=(*wire[to]==next);
        else wire[to]=next;
    }
    if (count!=2) throw std::logic_error("single-record overlap count");
    // Recover every wire solely from the endpoints and the first five
    // distinct primitive answers. Check both remaining equations offline.
    std::array<Word,9> recovered{};
    recovered[0]=A.first; recovered[1]=A.second; recovered[7]=B.first; recovered[8]=B.second;
    int left=0;
    for (int k=0;k<5;++k) left+=order[k];
    for (int i=1;i<=left;++i) recovered[i+1]=answers[i]^recovered[i-1];
    for (int i=7;i>=3+left;--i) recovered[i-1]=answers[i]^recovered[i+1];
    for (int i=1;i<=7;++i) if (recovered[i]!=addresses[i])
        throw std::logic_error("independent singleton addresses");
    for (int k=5;k<=6;++k) {
        int i=rounds[k];
        bool correct=answers[i]==(recovered[i-1]^recovered[i+1]);
        if (checks[k-5]!=correct) throw std::logic_error("independent singleton consistency");
    }
    return {checks[0],checks[1]};
}

static Order placement(int slot,bool reverse) {
    Order order{};
    for (int j=0;j<6;++j) order[j]=(j!=slot)!=reverse;
    order[6]=reverse;
    return order;
}
[[maybe_unused]] static Order fronts(unsigned k) {
    Order o{};
    for (int i=0;i<6;++i) o[i]=k&(1u<<i);
    o[6]=true; return o;
}

template<class F>
static void preset(F f,Word mask,Index seed) {
    std::mt19937_64 r(seed);
    for (int i:{3,4,5,6}) for (int j=0;j<3;++j) f(i,Word(r())&mask);
}

}
