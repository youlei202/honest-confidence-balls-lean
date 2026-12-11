"""Lift anchor bounds to a fine grid and prove a bound between fine points."""
from fractions import Fraction as F
import csv

def decimal_down(x, places=10):
    k = x.numerator * 10**places // x.denominator
    return f'{k // 10**places}.{k % 10**places:0{places}d}'

with open('anchors.csv') as f:
    rows = list(csv.DictReader(f))
assert [int(r['s_times_64']) for r in rows] == list(range(0,753,4))
anchors = [F(int(r['lower_times_2pow32']),2**32) for r in rows]

def interpolate(s):
    k = min(int(s*16),len(anchors)-2)
    t = s*16-k
    # f'' <= E[Z^2]=1. Subtract its sharp pointwise interpolation allowance.
    return (1-t)*anchors[k]+t*anchors[k+1]-t*(1-t)/(2*16**2)

grid = [F(j,256) for j in range(3006)] + [F('11.74')]
assert grid == sorted(set(grid)) and max(b-a for a,b in zip(grid,grid[1:])) == F(1,256)
with open('grid.csv','w') as f:
    f.write('s,coverage_lower\n')
    for s in grid:
        f.write(f'{decimal_down(s)},{decimal_down(interpolate(s))}\n')
i = min(range(len(grid)),key=lambda j:interpolate(grid[j]))
# 1/sqrt(2*pi) < .4, maximum distance 1/512.
bound = F(decimal_down(interpolate(grid[i]))) - F(2,5*512)
print('Anchor count',len(anchors),'minimum',decimal_down(min(anchors)))
print('Fine grid count',len(grid),'minimum',decimal_down(interpolate(grid[i])),'at',decimal_down(grid[i]))
print('TV allowance <=',decimal_down(F(2,5*512)))
print('Full compact lower bound >=',decimal_down(bound))
assert bound > F('.95')
