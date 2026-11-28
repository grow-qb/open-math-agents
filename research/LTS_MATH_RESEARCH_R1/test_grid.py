"""Use integer arithmetic for each nearest-frequency obstruction under test."""
def distance_numerator(k,p):
    r=k%p
    return min(r,p-r)


def is_prime(n):
    from math import isqrt
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))


def check(D,H):
    p=2*D*D*H+1
    while not is_prime(p):
        p+=1
    m=p//D
    checks=0
    points=set()
    for d in range(2,D+1):
        xi=(2*p+d)//(2*d)
        assert xi not in points and xi%p and 2*m*distance_numerator(d*xi,p)<=p
        points.add(xi)
        for v in range(1,D*H+1):
            if v%d:
                assert 2*D*distance_numerator(v*xi,p)>p
                checks+=1
    return p,checks


if __name__=='__main__':
    for D,H in [(10,2),(42,10),(100,50),(375,40)]:
        print(D,H,*check(D,H))
