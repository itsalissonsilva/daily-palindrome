"""Independent cap verification of all pilot candidates through width seven."""
import itertools, json, pathlib, sys
folder = pathlib.Path(__file__).resolve().parent
sys.path.insert(0,str(folder.parents[3]))
from research.mixed_seam import cap, C0, complement
front=[[17,13,14],[17,5,0],[17,6,11],[17,8,17]]
ends=[[3,3],[12,3],[4,7],[13,7],[9,7],[18,7]]
def prefixes(n):
    if n < 3:
        for x in itertools.product(range(19),repeat=n-1):
            yield [17,*x]
    else:
        for b in front:
            for x in itertools.product(range(19),repeat=n-(5 if n>=5 else 3)):
                for y in ends if n>=5 else [[]]:
                    yield b+list(x)+y
def count(a):
    x=a
    for t in range(24):
        if x[-1]==9 or (x[-1]>9)!=(t%8>=4):
            return t
        try:x=cap(x,t)
        except ValueError:return t+1
    return 25
for n in range(1,1+max(int(f.name.split('-')[1]) for f in folder.glob('evidence-*-24-0-1.json'))):
    data=json.loads((folder/f'evidence-{n}-24-0-1.json').read_text())
    for t,a in enumerate(data['best']):
        assert count(a)>t
    if n<=7:
        lens=list(map(count,prefixes(n)))
        assert len(lens)==data['checked']
        assert [sum(x>t for x in lens) for t in range(25)]==data['survived']
    print(n,data['checked'],len(data['best']))
