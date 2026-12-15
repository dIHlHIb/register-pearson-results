function checkNative(timing)
% Build a temporary MEX and compare it with the original MATLAB entry.
if nargin==0, timing=false; end
folder=tempname;
mkdir(folder);
clean=onCleanup(@() finish(folder)); %#ok<NASGU>
mex('-R2018a','-O','CXXFLAGS=$CXXFLAGS -std=c++17','-outdir',folder,'stepIntervals.cpp')
addpath(folder,'-begin');
assert(strcmp(which('stepIntervals'),fullfile(folder,['stepIntervals.' mexext])))
testBounds();
control=jsondecode(fileread('catalog_checks.json'));
t=readmatrix('quake_ms.csv');
t=1000*t(:,1)+t(:,2);
assert(numel(t)==127 && issorted(t) && all(t>=0 & t<365*86400000))
if timing
    fprintf('bin_ms,case,N,W,r,s,K,mex_us,original_us\n')
end
for ms=[3600000 600000 60000 1]
    assert(nnz([control.bin_ms]==ms)==1)
    ref=control([control.bin_ms]==ms).zero_based;
    assert(isequal(unique(ref(:,1)),(0:11).'))
    day=86400000/ms; N=365*day; W=30*day;
    z=floor(t/ms);
    [cuts,~,ind]=unique([0;z;min(N,z+day);N]);
    v=cumsum(accumarray(ind,[0;ones(size(t));-ones(size(t));0]));
    x=int64([diff(cuts),v(1:end-1),zeros(length(cuts)-1,1)]);
    for k=0:11
        len=max(0,min(cuts(2:end),(k+1)*W)-max(cuts(1:end-1),k*W));
        y=int64([len,v(1:end-1),zeros(size(len))]); y=y(len>0,:);
        f={@() stepIntervals(x,y,int64(1),int64(2)), ...
           @() pwlPearsonMatches(x,y,int64(1),int64(2))};
        correct=int64(ref(ref(:,1)==k,2:3))+int64(1);
        assert(isequal(f{1}(),correct))
        if ~timing, continue, end
        assert(isequal(f{2}(),correct))
        times=zeros(2,10);
        for j=1:10
            for h=1:2
                i=1+mod(j+h,2);
                tic; out=f{i}(); times(i,j)=toc*1e6;
                assert(isequal(out,correct))
            end
        end
        fprintf('%d,%d,%d,%d,%d,%d,%d,%.3f,%.3f\n',ms,k,N,W,size(x,1),size(y,1),size(correct,1),median(times,2))
    end
end
if ~timing, disp('C++ step interface and 48 catalogue queries passed.'); end
end

function testBounds()
y=int64([2^34,1024,0;2^34,-1024,0]);
r=stepIntervals([y;y],y,int64(999999),int64(1000000));
assert(isequal(r,pwlPearsonMatches([y;y],y,int64(999999),int64(1000000))))
x=int64([4 1 0;4 2 0;4 1 0]); y=int64([2 2 0;2 1 0]);
for p=-2:2
    assert(isequal(stepIntervals(x,y,int64(p),int64(2)), ...
        pwlPearsonMatches(x,y,int64(p),int64(2))))
end
assert(isequal(stepIntervals(x,y,int64(2),int64(2)),zeros(0,2,'int64')))
bad={double(x),int64([4 1025 0]),int64([2^36+1 0 0]),int64([4 0 1]), ...
    zeros(0,3,'int64'),int64([4 0]),int64([4 0 0;0 2 0])};
for i=1:length(bad)
    rejected=false;
    try
        out=stepIntervals(bad{i},y,int64(1),int64(2)); %#ok<NASGU>
    catch ex
        rejected=strcmp(ex.identifier,'StepIntervals:unsupported');
    end
    assert(rejected)
end
end

function finish(folder)
clear stepIntervals
if contains([pathsep path pathsep],[pathsep folder pathsep]), rmpath(folder); end
bin=fullfile(folder,['stepIntervals.' mexext]);
if isfile(bin), delete(bin); end
rmdir(folder)
end
