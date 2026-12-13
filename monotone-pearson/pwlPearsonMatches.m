function [intervals,screened] = pwlPearsonMatches(text, pattern, numerator, denominator,blocks,gap)
%PWLPEARSONMATCHES Strict, positive Pearson match intervals, one-based.
% Tables are int64 [length, initial value, per-sample increment].
% Constant windows and templates have undefined correlation and never match.
% The default limit is exactly 9999/10000. Requires MATLAB's Python interface.
% Optional positive int64 block count requires increments 3..5.
% Or pass "events", int64([toleranceNumerator,toleranceDenominator]) for spline screening.
% "chord", "bucket" and "dyadic" take the same tolerance and require W<=N<=2W.
% "box" allows N>=W and arbitrary increments, with optional tolerance.
% "auto" as the fifth argument needs no gap and allows all integer increments.
% screened is true only for a grid/screen certificate, not a direct fallback.
screened=false;
if nargin == 2
    numerator=int64(9999); denominator=int64(10000);
end
narginchk(2,6)
if nargin==3, error('Please specify both numerator and denominator.'); end
validateattributes(numerator,{'int64'},{'scalar','nonnegative'})
validateattributes(denominator,{'int64'},{'scalar','positive','>=',numerator})
persistent query screen events grid
if isempty(query)
    folder=string(fileparts(mfilename('fullpath')));
    query=pyrun(["import sys, runpy";"sys.path.insert(0, root)";"try:"; ...
        "    query = runpy.run_path(root + '/ramp_match.py')['matches']"; ...
        "finally:";"    sys.path.pop(0)"], "query",root=folder);
end
x=packRamps(text); y=packRamps(pattern);
threshold=py.fractions.Fraction(numerator,denominator);
autogrid=nargin==5 && (isstring(blocks) || ischar(blocks)) && isscalar(string(blocks)) && any(string(blocks)==["auto","box"]);
if nargin==6 || autogrid
    method=string(blocks);
    if autogrid
        gap=int64([1 1]);
        if method=="box", method="boxauto"; end
    end
    if ~autogrid && (~isscalar(method) || ~any(method==["events","chord","bucket","dyadic","box"]))
        error('Select "events", "chord", "bucket", "dyadic" or "box" mode.')
    end
    validateattributes(gap,{'int64'},{'numel',2,'positive'})
    if gap(1)>gap(2), error('Tolerance must not exceed one.'); end
    tol=py.fractions.Fraction(gap(1),gap(2));
    if method=="events"
        if isempty(events)
            folder=string(fileparts(mfilename('fullpath')));
            events=pyrun(["import sys, runpy";"sys.path.insert(0, root)";"try:"; ...
                "    events = runpy.run_path(root + '/event_screen.py')['sandwich']"; ...
                "finally:";"    sys.path.pop(0)"], "events",root=folder);
        end
        [res,flag]=pyrun(["yes,maybe,_ = events(x,y,threshold,tol)"; ...
            "flag = (yes == maybe)"; "res = yes if flag else query(x,y,threshold)"], ...
            ["res","flag"],events=events,x=x,y=y,threshold=threshold,tol=tol,query=query);
    else
        if isempty(grid)
            folder=string(fileparts(mfilename('fullpath')));
            grid=pyrun(["import sys";"sys.path.insert(0, root)";"try:"; ...
                "    import bucket_grid, coarse_grid, dyadic_grid, adaptive_grid, box_grid";"    grid = coarse_grid.exact_flag"; ...
                "finally:";"    sys.path.pop(0)"], "grid",root=folder);
        end
        [res,flag]=pyrun("res,flag = grid(x,y,threshold,tol,mode)", ...
            ["res","flag"],grid=grid,x=x,y=y,threshold=threshold,tol=tol,mode=method);
    end
    pairs=cell(res);
    screened=logical(flag);
elseif nargin==5
    validateattributes(blocks,{'int64'},{'positive','scalar'})
    if isempty(screen)
        folder=string(fileparts(mfilename('fullpath')));
        screen=pyrun(["import sys, runpy";"sys.path.insert(0, root)";"try:"; ...
            "    screen = runpy.run_path(root + '/certified_match.py')['bracket']"; ...
            "finally:";"    sys.path.pop(0)"], "screen",root=folder);
    end
    [res,flag]=pyrun(["yes,maybe,_ = screen(x,y,threshold,int(blocks))"; ...
        "flag = (yes == maybe)"; "res = yes if flag else query(x,y,threshold)"], ...
        ["res","flag"],screen=screen,x=x,y=y,threshold=threshold,blocks=blocks,query=query);
    pairs=cell(res);
    screened=logical(flag);
else
    pairs=cell(pyrun("answ = query(x, y, threshold)", "answ",query=query,x=x,y=y,threshold=threshold));
end
intervals=zeros(numel(pairs),2,'int64');
for k=1:numel(pairs)
    row=cell(pairs{k});
    intervals(k,:)=[int64(row{1}),int64(row{2})]+int64(1);
end
end

function result=packRamps(r)
validateattributes(r,{'int64'},{'ncols',3,'nonempty','real'})
result=py.list();
n=int64(0);
for i=1:size(r,1)
    if r(i,1)<=0 || r(i,1)>intmax('int64')-n
        error('Signal length must be positive and fit in int64.');
    end
    result.append(py.tuple({r(i,1),r(i,2),r(i,3)}));
    n=n+r(i,1);
end
end
