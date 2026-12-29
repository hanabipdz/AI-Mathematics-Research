"""Compare all profiles bit by bit and check the five-dimensional CNF geometry."""
from pathlib import Path
from itertools import combinations
from src.finite import rectangles
import tempfile, subprocess
R=Path(__file__).resolve().parent
def audit():
    assert __debug__
    def geometry(n):
        def equal(a,b,c,d):
            return a&b==c&d and a|b==c|d
        return {(a,b,c,d) for a,b,c,d in combinations(range(1<<n),4) if
                equal(a,b,c,d) or equal(a,c,b,d) or equal(a,d,b,c)}
    for n in (3,4,5):
        expected=geometry(n)
        actual=list(rectangles(n))
        assert len(actual)==len(expected) and {tuple(sorted(r)) for r in actual}==expected
        print('Q',n,'rectangles', len(expected),flush=True)
    with tempfile.TemporaryDirectory() as t:
        d=Path(t)
        for name in ['profiles','vertices']:
            subprocess.run(['g++','-std=c++20','-O3',str(R/'src'/f'{name}.cpp'),'-o',str(d/name)],check=True)
        subprocess.run([str(d/'profiles')],cwd=d,input=''.join(f'{i}\n' for i in range(1024)),capture_output=True,text=True,check=True)
        subprocess.run([str(d/'vertices')],cwd=d,check=True)
if __name__=='__main__':audit()
