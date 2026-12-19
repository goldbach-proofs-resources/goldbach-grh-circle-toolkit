import math, bisect
def sieve(n):
    a=bytearray([1])*(n+1); a[0]=a[1]=0
    i=2
    while i*i<=n:
        if a[i]: a[i*i::i]=bytearray(len(a[i*i::i]))
        i+=1
    return a
def spf(n):
    s=list(range(n+1)); i=2
    while i*i<=n:
        if s[i]==i:
            for j in range(i*i,n+1,i):
                if s[j]==j: s[j]=i
        i+=1
    return s
def omega(m,s):
    k=0
    while m>1: k+=1; m//=s[m]
    return k
def mobius(m,s):
    if m==1: return 1
    k=0
    while m>1:
        q=s[m]; k+=1
        if m%(q*q)==0: return 0
        while m%q==0: m//=q
    return -1 if k%2 else 1
NMAX=1300000
a=sieve(NMAX+2); s=spf(NMAX+2)
primes=[p for p in range(2,NMAX) if a[p]]
pmu=[mobius(p,s) for p in range(NMAX+1)]
pomega=[omega(p,s) for p in range(NMAX+1)]
print('%8s %8s %8s %9s %10s %9s %9s %9s'%('N','M_S','T3','resid','scale','mu_full','li_full','resid/sc'))
for N in [30030,60060,90090,120120,180180,240240,300300,420420,510510,690690,870870,1111110]:
    if N>NMAX: continue
    MS=0;T3=0;Lmu=0;Lli=0
    for p in primes:
        if p>=N: break
        m=N-p
        if m<2: continue
        if s[m]**5 > N:
            MS+=1
            if pomega[m]==3: T3+=1
            Lmu+=pmu[m]; Lli+=(-1)**pomega[m]
        else:
            # non-rough candidate: only small prime divisors of N contribute
            Lmu+=pmu[m]; Lli+=(-1)**pomega[m]
    piN=bisect.bisect_left(primes,N)
    scale=piN/math.log(math.log(N+16))
    resid=MS-2*T3
    ratio=max(abs(Lmu),abs(Lli))/scale
    print('%8d %8d %8d %9d %10.1f %9d %9d %9.3f'%(N,MS,T3,resid,scale,Lmu,Lli,resid/scale))
