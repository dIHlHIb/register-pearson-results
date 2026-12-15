function ok=stepCompare64(c,x,q,p,py)
% The caller bounds q*max(c,0), p*x and py by 4200000000.
a=uint64(max(c,0)*q);
ok=a.*a>uint64(x*p).*py;
end
