"""Directly count affine images and compare with the exact interval formula."""
from itertools import combinations


def ordinary_free(digits, k):
    D = set(digits)
    return not any(all(a+j*(b-a) in D for j in range(2,k))
                   for a,b in combinations(digits,2))


def exact_image_count(p,k,m,D):
    Q = 4*m*p
    palette = {2*p*j+u for j in D for u in range(p)}
    positive = all_frames = points = 0
    for s in range(1,p):
        for b in range(Q):
            if b not in palette:
                continue
            points += 1
            images = [(b+4*m*s*i) % Q for i in range(k)]
            if all(y in palette for y in images):
                labels = {y//(2*p) for y in images}
                assert len(labels)==1
                assert images[1]-images[0] != 0
                assert all(y==images[0]+i*(images[1]-images[0]) for i,y in enumerate(images))
                positive += images[1]>images[0]
                all_frames += 1
    h = sum(p-4*m*(k-1)*i for i in range(1,(p-1)//(4*m*(k-1))+1))
    assert points == len(D)*p*(p-1)
    assert positive == len(D)*h
    assert all_frames == 2*positive
    assert 16*m*m*all_frames <= len(D)*Q*(p-1)
    return Q*(p-1)


if __name__=='__main__':
    cases = outcomes = 0
    for p in [2,3,5,7,11,17,31,53]:
        for m in range(1,7):
            for k in [3,4,5,7]:
                for length in range(1,m+1):
                    for D in combinations(range(m),length):
                        if ordinary_free(D,k):
                            outcomes += exact_image_count(p,k,m,D)
                            cases += 1
    print('Testfälle',cases,'Abbildungen',outcomes)
