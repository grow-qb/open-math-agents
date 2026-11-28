"""Construct and verify finite divisor covers at a chosen multiplicative budget H."""
from math import gcd, lcm, log
from divisor_cover import least_prime_factors
from sys import argv


def floor_power_root(H, k):
    lo,hi = 1,H+1
    while hi-lo>1:
        mid = (hi+lo)//2
        if mid**k<=H:
            lo=mid
        else:
            hi=mid
    return lo


def narrow_cover(D,H):
    assert 2 <= H <= D
    least=least_prime_factors(D)
    T=floor_power_root(H,4)
    Y=1
    base=1
    while Y<T:
        nxt=lcm(base,Y+1)
        if nxt*nxt>T:
            break
        base=nxt
        Y+=1
    L=base*base
    block={}
    for b in range(1,T.bit_length()+1):
        primes=[p for p in range(max(Y+1,1<<b), min(T+1,1<<(b+1))) if least[p]==p]
        current=[]
        prod=1
        for p in primes:
            if prod*p>T:
                for s in current:
                    block[s]=prod
                current=[]
                prod=1
            current.append(p)
            prod*=p
        for s in current:
            block[s]=prod
    cover=set()
    rough_labels={}
    for d in range(1,D+1):
        q=d//gcd(d,L)
        rem=q
        multiplier=L
        if q*Y>D:
            for _ in range(2):
                if rem==1 or least[rem]>T:
                    break
                prime=least[rem]
                assert Y<prime
                multiplier*=block[prime]
                rem//=prime
        v=multiplier*rem
        assert v%d==0 and v<=D*H
        cover.add(v)
        if d> D//2 and least[d]>2*H:
            assert v not in rough_labels
            rough_labels[v]=d
    return len(cover),len(rough_labels),max(cover)


if __name__=='__main__':
    D=int(argv[1])
    for H in map(int,argv[2:]):
        count,obstruction,maximum=narrow_cover(D,H)
        print(D,H,count,obstruction,maximum,round(count/(D/log(2*H)),3))
