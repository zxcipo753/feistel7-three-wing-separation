#pragma once
#include <ostream>

namespace trace_log {
inline std::ostream* stream=nullptr;
inline unsigned call=0;
template<class... T>
void event(const char* name,const T&... fields) {
    if (!stream) return;
    *stream<<call<<'\t'<<name;
    ((*stream<<'\t'<<fields),...);
    *stream<<'\n';
}
}
