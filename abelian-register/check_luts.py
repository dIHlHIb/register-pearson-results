"""Map all five RTL tops to LUT4s, then simulate the resulting truth tables."""
from pathlib import Path
from random import Random
from collections import Counter
from tempfile import TemporaryDirectory
from shutil import copyfile
from functools import lru_cache
import json,os,subprocess


def vectors():
    for i in range(256):
        yield [i]*256
    for v in [0,1,31,32,255]:
        for j in [0,1,254,255]:
            yield [v if i==j else 0 for i in range(256)]
    rng=Random(9852)
    for _ in range(1024):
        yield list(rng.randbytes(256))


def check(top,net,reference=None,limit=4096,extra=()):
    cases=list(vectors())+list(extra)
    mask=(1<<len(cases))-1
    # Bit j of each integer simulates test vector j.
    values={'0':0,'1':mask}
    for i,b in enumerate(net['ports']['samples']['bits']):
        values[b]=sum(((v[i//8]>>(i%8))&1)<<j for j,v in enumerate(cases))
    gates={}
    for cell in net['cells'].values():
        if cell['type']=='$scopeinfo':
            continue
        assert cell['type']=='$lut'
        c=cell['connections']
        assert len(c['Y'])==1 and len(c['A'])<=4
        gates[c['Y'][0]]=c['A'],int(cell['parameters']['LUT'],2)

    @lru_cache(None)
    def read(k):
        if k in values:
            return values[k],0
        inputs,lut=gates[k]
        runs=[read(q) for q in inputs]
        value=0
        for code in range(1<<len(inputs)):
            if lut>>code&1:
                sel=mask
                for i,(v,depth) in enumerate(runs):
                    sel &= v if code>>i&1 else ~v
                value |= sel
        return value,1+max(z[1] for z in runs)

    out=[read(q) for q in net['ports']['report']['bits']]
    assert len(out)==16
    worst=0
    for j,v in enumerate(cases):
        got=sum((x>>j&1)<<i for i,(x,_) in enumerate(out))
        ref=sum(v)
        if reference is not None:
            want=reference(v)
        elif top=='exact256':
            want=ref
        elif top=='clip32':
            want=32*(sum(x>>5 for x in v[:248])+sum(min(x>>5,6) for x in v[248:]))+4096
        elif top=='fast29':
            want=29*(sum(x//29 for x in v[:255])+v[-1]//32)+3596
            assert abs(ref-got)<=3596
        elif top=='clip29':
            want=29*(sum(x//29 for x in v[:255])+min(v[-1]//29,7))+3596
            assert abs(ref-got)<=3596
        else:
            active=255 if top=='shift255' else 256
            offset=(active*31+(256-active)*255)//2
            want=(sum(x//32 for x in v[:active])<<5)+offset
        if got!=want or abs(ref-got)>limit:
            raise ValueError(f"wrong output for {top} on vector {j}")
        worst=max(worst,abs(ref-got))
    return dict(lut4_count=len(gates),lut_depth=max(d for x,d in out),
                cases=len(cases),largest_observed_error=worst)


def run():
    exe=os.environ.get('YOSYS','yosys')
    record={}
    with TemporaryDirectory() as tmp:
        copyfile(Path(__file__).with_name('adder_tree.v'),Path(tmp,'adder_tree.v'))
        for top in ['exact256','shift256','shift255','clip29','clip32']:
            cmd=f'read_verilog adder_tree.v; synth -flatten -top {top} -lut 4; write_json out.json'
            subprocess.run([exe,'-q','-p',cmd],cwd=tmp,check=True)
            model=json.loads(Path(tmp,'out.json').read_text())
            record[top]=check(top,model['modules'][top])
    return record


if __name__=='__main__':
    print(json.dumps(run(),indent=2))
