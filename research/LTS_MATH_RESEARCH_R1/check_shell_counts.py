"""Exact replay of the frame multiplicity bound for dyadic endpoint windows."""
from fractions import Fraction
from math import lcm


def verify(N,Q,B):
    assert 4*Q <= B
    shells=[]
    L=1
    while L<=N:
        if L>=2*B:
            m=L//B
            left=(L+1)//2
            right=min(3*L,(N+1)//2)
            intervals=[(left,right),(N+1-right,N+1-left)] if left<=right else []
            if len(intervals)==2 and intervals[0][1]+1>=intervals[1][0]:
                intervals=[(intervals[0][0],intervals[1][1])]
            shells.append((m,intervals))
        L*=2
    denom=lcm(*(m for m,_ in shells))
    best=0
    tested=0
    for x in range(1,N+1):
        for h in range(1,min(max(m for m,_ in shells), (N-x)//(2*Q)+1)):
            occurrences=0
            for m,intervals in shells:
                if h>=m:
                    continue
                for left,right in intervals:
                    lo=max(left,x+2*h*Q-(m-1)*Q)
                    hi=min(right,x+(m-1)*Q)
                    if lo>hi:
                        continue
                    # Centers have residue x modulo Q.
                    count=(hi-x)//Q-(lo-1-x)//Q
                    occurrences+=count*(denom//m)
            assert occurrences<=10*denom
            best=max(best,occurrences)
            tested+=1
    return tested,Fraction(best,denom)


if __name__=='__main__':
    for case in [(509,2,9),(1024,3,15),(2049,4,17),(1234,5,31)]:
        print(*case,*verify(*case))
