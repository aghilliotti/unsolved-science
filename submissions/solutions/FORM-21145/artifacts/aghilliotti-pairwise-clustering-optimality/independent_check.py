from fractions import Fraction
from functools import cache
from itertools import product

T = 70516


def cells(a, b, t):
    c00 = 500 * (a + b + t*t) + 180 * (a*(a-1) + b*(b-1))
    c00 += 600*a*b + 216*t*(a+b)
    row_0 = (500 + 7*180 + 8*300 + 108)*(a+b) + (500+16*108)*t
    c01 = row_0-c00
    c11 = T-row_0-c01
    assert all(c >= 0 for c in (c00, c01, c11))
    return (c00,c01,c11), (row_0,T-row_0)


@cache
def log_interval(x):
    if x < 1:
        low, high = log_interval(1/x)
        return -high, -low
    t = 1-1/x
    n = 48
    power = t
    lower = Fraction(0)
    for k in range(1,n+1):
        lower += power/k
        power *= t
    return lower, lower + power/((n+1)*(1-t))


def information(a,b,t):
    (d,j,e),(u,v)=cells(a,b,t)
    ans = (Fraction(0), Fraction(0))
    for c, norm in ((d,u*u),(j,u*v),(j,u*v),(e,v*v)):
        if c == 0:
            continue
        l,h = log_interval(Fraction(c*T,norm))
        weight = Fraction(c,T)
        ans = ans[0]+weight*l,ans[1]+weight*h
    return ans


hard = [(information(a,b,t),(a,b,t)) for a,b,t in product(range(9),range(9),(0,1))]
assert len(hard)==162
maximum=max(hard,key=lambda pair:pair[0][1])
soft=information(8,0,Fraction(1,2))
assert all(low <= high < Fraction(974,100000) for (low,high),_ in hard)
assert soft[0] > Fraction(1058,100000)
assert cells(8,0,Fraction(1,2))==((15069,20189,15069),(35258,35258))
print('hard max upper',float(maximum[0][1]),'achieved among',maximum[1])
print('soft lower',float(soft[0]))
