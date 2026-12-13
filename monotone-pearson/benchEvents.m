function benchEvents()
rng(1761,'twister')
a=make(96); b=make(64);
fprintf('text_runs,template_runs,N,W,threshold,tolerance_den,exact_ms,hybrid_ms,ratio,screened,intervals\n')
for row=[9900 100;9999 100;9999 10000;9999 1000000]'
    p=int64(row(1)); q=int64(10000); h=int64(row(2));
    direct=@() pwlPearsonMatches(a,b,p,q);
    hybrid=@() pwlPearsonMatches(a,b,p,q,"events",int64([1 h]));
    u=direct();
    [v,hit]=hybrid();
    assert(isequal(u,v))
    E=zeros(1,3); S=E;
    for i=1:3
        if mod(i,2)
            tic; direct(); E(i)=toc; tic; hybrid(); S(i)=toc;
        else
            tic; hybrid(); S(i)=toc; tic; direct(); E(i)=toc;
        end
    end
    fprintf('%d,%d,%d,%d,%.4f,%d,%.5f,%.5f,%.3f,%d,%d\n',size(a,1),size(b,1), ...
        sum(a(:,1)),sum(b(:,1)),double(p)/double(q),h,median(E)*1e3,median(S)*1e3, ...
        median(E)/median(S),hit,size(u,1))
end
end
function a=make(r)
a=zeros(r,3,'int64'); z=int64(1);
for j=1:r
    len=int64(randi([1000000,4000000])); s=int64(randi([3,5]));
    a(j,:)=[len,z,s]; z=z+len*s;
end
end
