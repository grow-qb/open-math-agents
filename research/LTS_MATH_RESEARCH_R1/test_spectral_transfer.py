"""Numerical checks of the weighted restriction proof; no asymptotic inference."""
import numpy as np


def test_case(N,p,local_p,Q,m):
    ix=np.arange(1-m,m)
    w=1-np.abs(ix)/m
    A={v+1 for v in range(N) if '2' not in np.base_repr(v,base=3)}
    assert all(2*b-a not in A for a in A for b in A if a<b)
    B=np.zeros(p)
    B[list(A)]=1
    alpha=len(A)/N
    F=B.copy()
    F[1:N+1]-=alpha
    fhat=np.fft.fft(F)/p
    U=np.array([any(2*max(1,N//15)*min(d*x%p,-d*x%p)<=p for d in range(1,4)) for x in range(p)])
    hhat=np.where(U,0,fhat)
    h=np.fft.ifft(hhat)*p
    v=np.arange(p)
    scale_inf=np.max(np.abs(hhat))
    accumulated=0
    for center in range(1+Q*(m-1),N-Q*(m-1)+1):
        points=center+Q*ix
        beta=w@B[points]/m
        weighted=np.zeros(local_p,complex)
        mean=w@h[points]/m
        weighted[ix%local_p]=w*(h[points]-mean)
        spectrum=np.fft.fft(weighted)/local_p
        assert np.max(np.abs(spectrum)) <= 2*p/local_p*scale_inf + 1e-10
        energy=np.sum(np.abs(spectrum)**2)
        assert energy <= w@np.abs(h[points])**2/local_p+1e-10
        accumulated+=energy
        local=w*B[points]
        count=sum(local[i]*local[j]*local[(i+j)//2] for i in range(len(ix))
                  for j in range(len(ix)) if (i+j)%2==0)
        assert abs(count-np.sum(local**3))<1e-9
        model=sum(w[i]*w[j]*w[(i+j)//2] for i in range(len(ix))
                  for j in range(len(ix)) if (i+j)%2==0)
        assert model>=m*m/16
        assert abs(np.sum(local)-beta*m)<1e-9
    assert accumulated/N <= m/local_p*alpha+1e-10
    for t in range(local_p):
        phases=t/local_p-Q*v/p
        kernel=np.exp(2j*np.pi*np.outer(phases,ix))@w
        assert np.max(np.abs(kernel.imag))<1e-9
        assert np.min(kernel.real)>-1e-9
        assert abs(np.sum(kernel.real)-p)<1e-8
    return len(A),len(range(1+Q*(m-1),N-Q*(m-1)+1))


if __name__=='__main__':
    for params in [(80,173,31,3,7),(200,409,53,6,12),(400,809,71,10,16)]:
        print(params,test_case(*params))
