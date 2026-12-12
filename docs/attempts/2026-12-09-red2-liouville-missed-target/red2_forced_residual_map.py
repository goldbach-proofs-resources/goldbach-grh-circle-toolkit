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
NMAX=400000
a=sieve(NMAX+2); s=spf(NMAX+2)
primes=[p for p in range(2,NMAX) if a[p]]
def forced(N):
    MS=0; T3=0
    for p in primes:
        if p>=N: break
        m=N-p
        if m<2: continue
        if s[m]**5 > N:
            MS+=1
            if omega(m,s)==3: T3+=1
    piN=bisect.bisect_left(primes,N)
    scale=piN/math.log(math.log(N+16))
    return MS, T3, MS-2*T3, scale, (MS-2*T3)/scale
rows=[]
for N in range(2000, 400000, 2000):
    if N%2: continue
    MS,T3,resid,scale,ratio=forced(N)
    rows.append((ratio,N,MS,T3,resid,scale))
over=[r for r in rows if r[0]>1]
print('scanned', len(rows), 'even N in [2000, 400000)')
print('with forced residual > budget:', len(over))
print('  ratio range: %.3f .. %.3f' % (min(r[0] for r in rows), max(r[0] for r in rows)))
print('  N with ratio > 1 (first 15):', [r[1] for r in over[:15]])
best=sorted(rows, reverse=True)[:8]
for r,N,MS,T3,resid,scale in best:
    print('  N=%-8d M_S=%-7d T3=%-6d resid=%-8d scale=%-9.1f ratio=%.3f'%(N,MS,T3,resid,scale,r))
