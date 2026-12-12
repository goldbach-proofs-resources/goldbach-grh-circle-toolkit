import math
# verify: wm = mu(m)*(-1)^Omega ; then wm*(-1)^Omega = mu(m)*((-1)^Omega)^2 = mu(m) since (+-1)^2=1
# so Chen's L = sum mu(N-p) -- exactly the mu channel at t=1.
# And wm = mu(m)*(-1)^Omega: for squarefree m, mu=(-1)^omega=(-1)^Omega, so wm = (-1)^Omega*(-1)^Omega = 1. For non-squarefree mu=0 so wm=0.
# Hence wm = indicator(squarefree) which is in {0,1} <= 1_rough. 
# Chen's W = wm - 1/2 sum_q wp. To make W = wm we need wp=0, allowed iff rough((N-p)/q) false for all q in band.
# But band q are prime factors of N-p; (N-p)/q still has all factors >= z0 if N-p does -> rough true -> wp >= 1, cannot be 0.
# So W = wm - (1/2)*|band| at minimum. Recompute M-T-E with minimum wp.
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
def fac(m,s):
    f=[];k=0
    while m>1:
        q=s[m];f.append(q);k+=1
        while m%q==0:m//=q
    return f,k
for N in [100,1000,10000,100000]:
    a=sieve(N+2);s=spf(N+2);P=[p for p in range(2,N) if a[p]]
    z0=2;z1=int(math.ceil(N**(1/3)))+1
    M=0.0;L=0.0;T=0.0;E=0.0
    for p in P:
        m=N-p
        if m<2:continue
        f,k=fac(m,s);sqfree=(len(f)==k)
        wm=1.0 if sqfree else 0.0
        band=[q for q in set(f) if z0<=q<z1]
        # minimal wp: 1 if (N-p)/q rough at z0, else 0 ; constraint wp>=that and wp>=0
        wp_sum=0.0
        for q in band:
            f2,k2=fac(m//q,s)
            if f2 and all(r>=z0 for r in f2): wp_sum+=1.0
        W=wm-(1/2)*wp_sum
        M+=W
        L+=W*((-1)**k)
        rough=all(q>=z0 for q in f)
        if rough and k==3 and len(band)==1 and all(m%(q*q)!=0 for q in band):T+=1
        if rough and any(m%(q*q)==0 for q in band):E+=1
    scale=len(P)/math.log(math.log(N+16))
    print('N=%-6d M=%.0f L=%.1f M-T-E=%.0f scale=%.1f exceed=%s' % (N,M,L,M-T-E,scale,M-T-E>scale))
