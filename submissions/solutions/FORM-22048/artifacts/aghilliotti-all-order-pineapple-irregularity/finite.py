from fractions import Fraction
from sys import argv

Q=2**56

def root_floor(n,a):
    """Lower root bound for the pineapple with clique size a+1."""
    lo,hi=a*Q,n*Q
    L=n-a-1
    while hi-lo>1:
        m=(lo+hi)//2
        if m*(m+Q)*(m-a*Q) <= L*(m+(1-a)*Q)*Q**2:
            lo=m
        else:
            hi=m
    return lo

def best_pineapple(n):
    entries=[]
    for a in range(1,n):
        L=n-a-1
        nr=n*root_floor(n,a)-Q*(a*(a+1)+2*L)
        entries.append((nr,a))
    top,a=max(entries)
    assert all(nr+n<top for nr,b in entries if b!=a), (n,entries)
    return top,a

def margin(n,a,C,t):
    L=n-a-1
    scale=n*Q
    x=C+(a*(a+1)+2*(L+t))*Q
    # (x/scale)*(x/scale-a)-t-L*((x/scale)-a+1)/(x/scale+1)
    num=(x*(x-a*scale)-t*scale**2)*(x+scale)-L*(x+(1-a)*scale)*scale**2
    return num,x+scale

def brute_profiles(n,a,t):
    L=n-a-1
    def go(c,L,t,result):
        if c==a-1:
            if t==(a-1)*L:
                yield result+[L]
            return
        for v in range(L+1):
            if c*v<=t and t-c*v<=(L-v)*(a-1):
                yield from go(c+1,L-v,t-c*v,result+[v])
    yield from go(0,L,t,[])

def psd_profile(n,a,C,t,counts):
    """Exact positive definiteness by clique Schur complement and LDL."""
    L=n-a-1
    x=Fraction(C+(a*(a+1)+2*(L+t))*Q,n*Q)
    suffix=[sum(counts[d:]) for d in range(a)]
    A=[[x*(x+1)*(i==j)-x-(suffix[max(i,j)] if max(i,j)<a else 0)
        for j in range(a+1)] for i in range(a+1)]
    for i in range(a+1):
        if A[i][i]<=0:
            return False
        for j in range(i+1,a+1):
            for k in range(j,a+1):
                A[j][k]-=A[i][k]*A[i][j]/A[i][i]
    return True

def verify_upto(end):
    profiles=[]
    trace_exceptions=[]
    max_residual=0
    for n in range(3,end+1):
        C,optimal=best_pineapple(n)
        expected = 2 if n <= 7 else 5 if n <= 9 else (n+1)//2+1
        assert optimal+1 == expected, (n, optimal+1, expected)
        traces=0
        for a in range(2,n):
            L=n-a-1
            right=L*(a-1)
            if right==0:
                continue
            lo,hi=1,right
            while lo<hi:
                mid=(hi+lo)//2
                num,den=margin(n,a,C,mid)
                next_num,next_den=margin(n,a,C,mid+1)
                if num*next_den <= next_num*den:
                    hi=mid
                else:
                    lo=mid+1
            center=lo
            if margin(n,a,C,center)[0]>0:
                continue
            lo,hi=1,center
            while lo<hi:
                mid=(hi+lo)//2
                if margin(n,a,C,mid)[0]<=0:hi=mid
                else:lo=mid+1
            low=lo
            lo,hi=center,right
            while lo<hi:
                mid=(hi+lo+1)//2
                if margin(n,a,C,mid)[0]<=0:lo=mid
                else:hi=mid-1
            for t in range(low,lo+1):
                traces+=1
                num,den=margin(n,a,C,t)
                r=t%(a-1)
                if num+r*(a-1-r)*(n*Q)**3>0:
                    continue
                trace_exceptions.append((n,a,t))
                assert (n,a,t)==(9,3,2), (n,a,t,optimal)
                for profile in brute_profiles(n,a,t):
                    assert psd_profile(n,a,C,t,profile),(n,a,t,optimal,profile)
                    profiles.append((n,a,t,profile))
        max_residual=max(max_residual,traces)
        if n<16 or n%40==0:
            print(n,optimal+1,traces,flush=True)
    if end>=9:
        assert trace_exceptions==[(9,3,2)] and len(profiles)==2
    print('trace exceptions',trace_exceptions,'tested profile count',len(profiles),
          'max secant failures per n',max_residual,flush=True)

if __name__=='__main__':
    verify_upto(int(argv[1]) if len(argv)>1 else 255)
