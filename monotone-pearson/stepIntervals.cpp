// MATLAB entry point. Inputs are int64, output endpoints are one-based.
#include "mex.h"
#include "native_step.hpp"

namespace {
const mxInt64* data(const mxArray* a) {
    if (!mxIsInt64(a) || mxIsComplex(a) || mxIsSparse(a) || mxGetNumberOfDimensions(a)!=2)
        throw std::invalid_argument("Expected a real full int64 matrix.");
    return mxGetInt64s(a);
}
steps::Runs table(const mxArray* a) {
    auto p=data(a);
    auto m=mxGetM(a);
    if (mxGetN(a)!=3 || !m || m>steps::max_pairs)
        throw std::invalid_argument("Expected a nonempty three-column step table within the run limit.");
    steps::Runs rows;
    rows.reserve(m);
    for (mwSize i=0;i<m;++i) {
        if (p[i+2*m]!=0) throw std::invalid_argument("Expected zero increments.");
        rows.emplace_back(p[i],p[i+m]);
    }
    return rows;
}
steps::I scalar(const mxArray* a) {
    if (mxGetNumberOfElements(a)!=1) throw std::invalid_argument("Expected a scalar threshold component.");
    return *data(a);
}
}

void mexFunction(int nlhs,mxArray* plhs[],int nrhs,const mxArray* prhs[]) {
    if (nrhs!=4 || nlhs!=1)
        mexErrMsgIdAndTxt("StepIntervals:arity","Request one result with four inputs.");
    try {
        auto ranges=steps::query(table(prhs[0]),table(prhs[1]),scalar(prhs[2]),scalar(prhs[3]));
        mwSize n=ranges.size();
        plhs[0]=mxCreateNumericMatrix(n,2,mxINT64_CLASS,mxREAL);
        auto p=mxGetInt64s(plhs[0]);
        for (mwSize i=0;i<n;++i) {
            p[i]=ranges[i].first+1;
            p[i+n]=ranges[i].second+1;
        }
    } catch (const std::exception& e) {
        mexErrMsgIdAndTxt("StepIntervals:unsupported","%s",e.what());
    }
}
