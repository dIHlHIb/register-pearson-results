"""Summarize the bundled timing CSVs. No machine-specific speed tests."""
from collections import defaultdict
import csv
from statistics import median


def grouped(name,keys,metrics):
    table=defaultdict(list)
    with open(name,newline='') as src:
        for row in csv.DictReader(src):
            k=tuple(int(row[x]) for x in keys)
            table[k].append(row)
    for k,rows in sorted(table.items()):
        assert sorted(int(r['run']) for r in rows)==[1,2,3]
        assert len({r['K'] for r in rows})==1
        yield k,{f:median(float(row[f]) for row in rows) for f in metrics}


def show(name,keys,metrics):
    tests=list(grouped(name,keys,metrics))
    print(name, *metrics)
    for n in sorted({k[0] for k,_ in tests}):
        by_n=[row for k,row in tests if k[0]==n]
        if len(by_n)==12:
            print(n,*(f'{median(row[f] for row in by_n):.3f}' for f in metrics))
        else:
            assert len(by_n)==36
            for r in (32,128,512,2048):
                ratios=[]
                for s in (8,32,128):
                    values=[min(row['prefix_us'],row['histogram_us'])/row['auto_us']
                            for k,row in tests if k[:3]==(n,r,s)]
                    assert len(values)==3
                    ratios.append(f'{median(values):.2f}')
                print(n,r,*ratios)


if __name__=='__main__':
    show("native_timing.csv",['N','r','s','case'],
         ['prepare_us','auto_us','prefix_us','histogram_us','sorted_us'])
    show("mex_timing.csv",['N','case'],['mex_us','original_us'])
