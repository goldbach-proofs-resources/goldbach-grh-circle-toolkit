# R(i): exact per-prime bound min over (a),(b), summed over odd primes, vs first moment m ln N.
import math
def primes(n):
    s=bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(3,n+1) if s[i]]
for m in [10**4,10**5,10**6,10**7]:
    P=primes(m)
    orig=0; full=0; best=0
    for q in P:
        Q=q*q
        a=(Q-1)/2*math.log(2)+m*math.log((Q-1)/(2*Q))
        b=math.log(2)-0.0966*m*m/Q if Q>=m else 0
        if q*q<m:
            orig+=-(m/2)*math.log(2); full+=a
        else:
            orig+=b; full+=b
        best+=min(a, b if Q>=m else a, 0)
    scale=m**1.5/math.log(m)
    print(m, round(-orig/scale,3), round(-full/scale,3), round(-best/scale,3))
