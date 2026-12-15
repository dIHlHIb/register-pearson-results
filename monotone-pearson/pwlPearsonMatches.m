function [intervals,screened] = pwlPearsonMatches(text, pattern, numerator, denominator,blocks,gap)
%PWLPEARSONMATCHES Strict Pearson match intervals, one-based.
% Tables are int64 [length, initial value, per-sample increment].
% Constant windows and templates have undefined correlation and never match.
% The default limit is exactly 9999/10000. Requires MATLAB's Python interface.
% Negative thresholds support direct evaluation and exact fallback in "auto".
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
validateattributes(numerator,{'int64'},{'scalar'})
validateattributes(denominator,{'int64'},{'scalar','positive','>=',numerator})
if numerator < -denominator, error('Threshold below -1.'); end
if nargin<=4
    [intervals,fast]=stepPearson64(text,pattern,numerator,denominator);
    if fast, return, end
end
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
if numerator<0 && nargin>4
    if nargin~=5 || ~autogrid || string(blocks)~="auto"
        error('Negative thresholds support direct evaluation and auto only.')
    end
    pairs=pyrun("answ = query(x, y, threshold)", "answ",query=query,x=x,y=y,threshold=threshold);
elseif nargin==6 || autogrid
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
    pairs=res;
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
    pairs=res;
    screened=logical(flag);
else
    pairs=pyrun("answ = query(x, y, threshold)", "answ",query=query,x=x,y=y,threshold=threshold);
end
% Transfer endpoints in one signed 64-bit array. Keep indexing integer
% through the one-based conversion even above flintmax.
if int64(py.len(pairs))==0
    intervals=zeros(0,2,'int64');
else
    flat=pyrun(["from array import array"; ...
        "flat = array('q', (v+1 for pair in intervals for v in pair))"], ...
        "flat",intervals=pairs);
    intervals=reshape(int64(flat),2,[]).';
end
end

function result=packRamps(r)
validateattributes(r,{'int64'},{'ncols',3,'nonempty','real'})
% A one-row table may cross the interface as a vector.
result=pyrun(["rows = rows64.tolist()"; ...
    "if not isinstance(rows[0], list): rows = [rows]"; ...
    "if any(r[0] <= 0 for r in rows) or sum(r[0] for r in rows) >= (1 << 63):"; ...
    "    raise ValueError('Lengths must be positive and their sum must fit int64')"; ...
    "packed = list(map(tuple, rows))"],"packed",rows64=r);
end
