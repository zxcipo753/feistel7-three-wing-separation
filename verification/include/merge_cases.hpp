#pragma once
namespace fixedmerge {
using namespace feistel;
struct Line {Word a,b,c,l,d,s,u; Block input,output;};
struct Check {bool shifted=false,isolated=false,three=false,both=false,topology=false,four=false,reflected_pair=false;};
using Graph=std::multiset<Block>;

// Retrospective snapshot with the public masks of precisely the first k
// rows. The queries below never enter the
// online simulator. Their values are integrated out in the certificate law.
template<class P>
static Graph incident(const std::array<Line,3>& rows,unsigned count,Block old_left,Block old_right,P& permute) {
    std::map<Word,Word> f1,f2,f6,f7;
    for (unsigned i=0;i<count;++i) {
        const Line& r=rows[i];
        f1[r.s]=r.input.first^r.l; f2[r.l]=r.s^r.a;
        f6[r.d]=r.u^r.c; f7[r.u]=r.output.second^r.d;
    }
    Graph graph;
    for (auto [s,v]:f1) for (auto [l,w]:f2) {
        auto [u,z]=permute(Block{l^v,s});
        auto t=f7.find(u);
        if (t==f7.end()) continue;
        auto y=f6.find(z^t->second);
        if (y==f6.end()) continue;
        Word a=s^w,c=u^y->second;
        if (a==old_left.first || a==old_left.second || c==old_right.first || c==old_right.second)
            graph.emplace(a,c);
    }
    return graph;
}

template<class F,class P,class GroupObserved>
static Check sample(F ask,P permute,const std::string& order,GroupObserved group_observed) {
    Word t=ask(4,0),v=ask(4,1),delta=t^v;
    if (!delta) return {};
    if (order!="rowwise") {
        Word left=ask(3,0),other=ask(3,delta);
        if (order=="preleft") {
            for (auto [a,b]:{Block{0,0},Block{delta,1},Block{delta,0},Block{0,1}}) {
                Word l=b^(a?other:left);
                Word s=a^ask(2,l);
                ask(1,s);
            }
        }
        ask(5,t);
        group_observed(0);
        ask(5,v);
        group_observed(1);
    }
    auto expose=[&](Word a,Word b,Word c) {
        Word l=b^ask(3,a),d=b^ask(5,c);
        Word s=a^ask(2,l),u=c^ask(6,d);
        Word x=l^ask(1,s),z=d^ask(7,u);
        return Line{a,b,c,l,d,s,u,{x,s},{u,z}};
    };
    std::array<Line,3> rows{expose(0,0,t),expose(delta,0,v),expose(0,1,v)};
    Check out;
    out.shifted=out.isolated=out.three=true;
    Block first_image{};
    for (unsigned i=0;i<3;++i) {
        auto& x=rows[i];
        Block image=permute(x.input);
        if (i==0) first_image=image;
        out.three &= image==x.output;
        for (unsigned j=0;j<i;++j) {
            auto& y=rows[j];
            out.isolated &= x.l!=y.l && x.d!=y.d && x.s!=y.s && (x.s^y.s)!=delta &&
                            x.u!=y.u && (x.u^y.u)!=delta;
        }
    }
    Graph two{{0,t},{delta,v}},three=two;
    three.emplace(0,v);
    out.topology=incident(rows,2,{0,delta},{t,v},permute)==two &&
                 incident(rows,3,{0,delta},{t,v},permute)==three;
    out.both=out.isolated && out.three;
    if (out.both && !out.topology) throw std::logic_error("isolation certificate");
    auto h=expose(delta,1,t);
    // Reading an already fixed permutation after the last callback can only
    // affect this retrospective statistic. All simulator answers are frozen.
    Block fourth_image=permute(h.input);
    out.four=out.three && fourth_image==h.output;
    out.reflected_pair=fourth_image==Block{first_image.first,first_image.second^1U};
    return out;
}

}
