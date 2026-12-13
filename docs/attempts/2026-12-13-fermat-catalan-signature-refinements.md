# Fermat–Catalan: current proof progress and detailed reductions

**Status as of 2026-12-13.** This note consolidates the earlier ABC finiteness argument with the exponent-signature reduction and reciprocal-sum refinements. It separates elementary deductions proved here from literature inputs and conditional preprint claims. It does not prove the sharp Fermat–Catalan list.

## Status at a glance

| Claim | Status | What the claim does not establish |
| :--- | :--- | :--- |
| ABC implies finiteness of primitive Fermat–Catalan power triples | Proved here assuming the standard ABC conjecture | No explicit practical bound or classification |
| Divisor-minimal hyperbolic signatures containing exponent 2 | Elementary signature classification proved below | Does not solve any equation in a surviving signature |
| Reciprocal-sum cutoff 61/66 after published fixed-signature cases | Deduced from the cited survey's solved-signature table | Depends on the table's coverage convention for permutations/signs; not a new classification |
| Cutoff 71/78 using the cited 2026 n=11 preprint | Conditional on that preprint's theorem | The preprint proof has not been independently verified here |
| Tower-height bounds | Deduced from the cited effective-ABC theorem and the stated signature cutoffs; the sharper one also needs the n=11 premise | Bounds are far too large for direct enumeration; this deduction itself is not Lean formalized here |
| Lean formalization | Not done | No theorem in this note has been checked by Lean's kernel |

The separate note [2026-12-13-abc-to-fermat-catalan.md](2026-12-13-abc-to-fermat-catalan.md) gives the original ABC argument. This document expands its scope and records exactly where the newer deductions stop.

## 1. Setup and conventions

We consider positive integers satisfying

    A + B = C,    A = x^m,    B = y^n,    C = z^k,
    gcd(x,y,z) = 1,    m,n,k >= 2,    1/m + 1/n + 1/k < 1.

The last inequality is the hyperbolic condition. Write S = 1/m + 1/n + 1/k. A signature is the multiset of exponents {m,n,k}; when useful, sort it as m <= n <= k. Sorting describes the multiset only. It does not move a term from one side of A+B=C to the other.

The bases are pairwise coprime. For example, if a prime p divides both x and y, then p divides C=A+B and hence z, contrary to gcd(x,y,z)=1. The same argument works for each pair. Consequently A,B,C are pairwise coprime too, so the ABC inequality applies to them.

The conventional finiteness statement counts distinct power triples (A,B,C), with the usual identification that changing an exponent on base 1 does not create a new triple. If all bases exceed 1, bounded power values also bound the exponents.

## 2. Divisor reduction and the minimal-signature theorem

Suppose a term is u^e and d is a divisor of e with d >= 2. Replace that term by

    u^e = (u^(e/d))^d.

This changes only its exponent and base representation. It preserves the term's value, sign, and position in the equation. It also preserves the prime divisors of its base, since u and u^(e/d) have the same prime support. Thus primitivity is preserved. The exponent 2 cannot be reduced to another exponent at least 2, so any signature containing 2 can be written as (2,a,b) throughout the reduction.

For a,b >= 2, call the pair hyperbolic when 1/2 + 1/a + 1/b < 1, equivalently 1/a + 1/b < 1/2. Call a hyperbolic pair divisor-minimal if replacing either coordinate by any proper divisor d >= 2 never leaves a hyperbolic pair after re-sorting. A reduction strictly lowers the sum of the exponents, so repeated reductions terminate. Therefore every hyperbolic signature containing 2 has at least one divisor-minimal descendant.

### Theorem

Every divisor-minimal hyperbolic signature containing exponent 2 is one of:

1. (2,p,q), where p and q are primes and 1/p + 1/q < 1/2;
2. (2,4,p), where p >= 5 is prime; or
3. one of the twelve exceptional signatures

       (2,3,8), (2,3,9), (2,3,10), (2,3,12),
       (2,3,15), (2,3,25), (2,4,6), (2,4,8),
       (2,4,9), (2,5,6), (2,5,9), (2,6,6).

### Proof, including boundary cases

Sort a <= b. Hyperbolicity is exactly 1/a + 1/b < 1/2. In particular a cannot be 2: that would give a sum at least 1/2 before adding the exponent-2 term.

**Case a=3.** The inequality is 1/b < 1/6, so b >= 7. A proper divisor d of b gives a hyperbolic reduced pair (3,d) exactly when d >= 7. Hence a minimal b has no proper divisor at least 7. If b is composite, let p be its least prime divisor. Then b/p is a proper divisor and must be at most 6. Also p<=b/p, so b<=36. Checking composite b from 7 through 36 and rejecting any with a proper divisor at least 7 leaves exactly 8, 9, 10, 12, 15, and 25. If b is prime, it is at least 7 and belongs to the prime family. This also explains why checking only small factor pairs is insufficient: 16=4·4 has both displayed factors below 7, but its proper divisor 8 gives a hyperbolic reduction.

**Case a=4.** Hyperbolicity is 1/b < 1/4, so b >= 5. A proper divisor d gives a hyperbolic pair (4,d) exactly when d >= 5. For a composite minimal b, the quotient by its least prime divisor must be at most 4; the least prime divisor is at most that quotient, so b<=16. Checking composite b from 5 through 16 and testing all proper divisors leaves 6, 8, and 9. Prime b >= 5 gives (2,4,p).

**Case a=5.** Since b >= a, every b >= 5 is initially hyperbolic. After reducing b to d and re-sorting, the pair is hyperbolic exactly when 1/5 + 1/d < 1/2, or d >= 4. Thus a minimal composite b has every proper divisor below 4. Its quotient by its least prime divisor is then at most 3; the least prime divisor is at most that quotient, so b<=9. The composite candidates 6, 8, 9 leave 6 and 9: b=8 is not minimal because its divisor 4 gives the still-hyperbolic pair (4,5). Prime b >= 5 belongs to the prime family. The pair (4,5), which can arise by sorting a reduction, is already included in (2,4,p) with p=5.

**Case a=6.** For b >= 6 the pair is hyperbolic. If b > 6, reducing the exponent 6 to its divisor 3 gives the pair (3,b), which is hyperbolic because 1/3 + 1/b < 1/2 exactly when b > 6. For b=6, reducing either coordinate gives only divisors 2 or 3; the resulting sorted reciprocal sums are at least 1/2, so none is hyperbolic. Thus the sole minimal pair here is (6,6).

**Case a >= 7.** If a is composite and not a power of 2, it has an odd prime divisor p >= 3. Reducing a to p is hyperbolic: for p=3 use 1/3 + 1/b <= 1/3 + 1/7 < 1/2; for p >= 5 use 1/p + 1/b <= 1/5 + 1/7 < 1/2. If a is a power of 2, then a >= 8 and reducing it to 4 gives 1/4 + 1/b <= 1/4 + 1/8 < 1/2. Therefore minimality forces a to be prime.

If b is composite and not a power of 2, choose an odd prime divisor p of b. When p=3, reducing b to 3 and re-sorting gives (3,a), hyperbolic since a >= 7. When p >= 5, both p >= 5 and a >= 7, so their reciprocal sum is below 1/2. If b is a power of 2, then b >= 8 and reducing it to 4 gives (4,a), again hyperbolic. Therefore b is prime as well. The result is the prime-pair family and completes the proof.

The theorem classifies only terminal exponent patterns under this divisor operation. It does not say every equation with one of these patterns has a solution, nor that every surviving pattern has been classified by another method.

## 3. Ordinary ABC gives finiteness, not the sharp list

Sort m <= n <= k. The hyperbolic condition gives the uniform estimate S <= 41/42. The extremal case is (2,3,7). To check the other cases: if m=2,n=4 then k>=5 and S<=19/20; if m=2,n>=5 then S<=9/10; if m>=3,n=3 then k>=4 and S<=11/12; and if m>=3,n>=4 then S<=5/6. Each is at most 41/42.

Pairwise coprimality gives rad(ABC)=rad(xyz)<=xyz. Since A<C and B<C,

    x < C^(1/m),    y < C^(1/n),    z = C^(1/k),

and hence rad(ABC) < C^S <= C^(41/42). Apply ABC with epsilon=1/42. For some constant K depending on epsilon,

    C <= K rad(ABC)^(43/42)
      < K C^((41/42)(43/42))
      = K C^(1763/1764).

Thus C^(1/1764) < K (or <=K after harmlessly enlarging K), so C is bounded by K^1764. There are only finitely many integer triples (A,B,C) below that bound. When all bases exceed 1, the exponents are bounded as well because 2^m, 2^n, 2^k <= C.

This is a finiteness argument under ordinary ABC, whose constant is ineffective in the conjecture as normally stated. It does not identify the triples below the bound. A bound on all possible solutions is logically different from a classification of those solutions.

## 4. Reciprocal-sum sieve from solved fixed signatures

This section uses published fixed-signature classifications as literature input. It does not reprove those classifications. The cited Ratcliffe–Grechuk survey summarizes solved signatures up to permutations. The cutoff arguments below are elementary once those entries are accepted.

### Published-results cutoff: 61/66

For sorted m <= n <= k and S<1, if S > 61/66 then only the following cases can occur:

| Small exponents | Consequence of S > 61/66 and S < 1 |
| :--- | :--- |
| m >= 3 | Impossible: the largest hyperbolic value is 11/12 < 61/66 |
| (m,n)=(2,3) | 7 <= k <= 10, since 1/2+1/3+1/k > 61/66 iff k < 11 |
| (m,n)=(2,4) | k=5; k>=5 is required by S<1 and the strict lower cutoff forces k<6 |
| m=2,n>=5 | Impossible: S<=1/2+2/5=9/10 < 61/66 |

The cited survey lists (2,3,k) for 7<=k<=10 and (2,4,5) among its solved cases, unconditionally in the cited table. Subject to the survey's stated coverage of permutations and corresponding sign placements, any primitive Fermat–Catalan solution not covered by those cases must therefore have S<=61/66. This is a sieve on the reciprocal sum, not a proof that the listed cases contain no solutions or that the full sharp Fermat–Catalan list is established.

### Sharper cutoff conditional on the n=11 preprint

Manvir Jaswal's 2026 preprint page states unconditional classifications for x^2+y^3=z^n at n=11, 17, and 19. If its n=11 result is accepted, the same exhaustion gives: S>71/78 can occur only for (2,3,k) with 7<=k<=12, (2,4,5), (2,4,6), or (3,3,4). If m>=3, then m=n=3 is the only case above 71/78: hyperbolicity forces k>=4 and the strict cutoff forces k=4; if m=3,n>=4 then S<=5/6. For (2,3,k), the cutoff is equivalent to k<13, together with k>=7. For (2,4,k), hyperbolicity requires k>=5 and the cutoff forces k<=6. If n>=5 with m=2, then S<=9/10<71/78.

The survey covers the other signatures in this finite list, while the 2026 preprint supplies the additional (2,3,11) case. Because 3 and 11 are odd, sign changes allow the relevant placements to be expressed in the canonical x^2+y^3=z^11 form; the survey's permutation convention is still the premise for its other entries. Thus, conditional on the n=11 theorem and the survey's stated signature coverage, every not-yet-covered solution has S<=71/78. The preprint proof has not been independently checked for this note; 61/66 remains the cutoff based only on the cited published-results table.

## 5. Conditional effective height bounds

For a primitive solution, the radical estimate above gives rad(ABC)<C^S. The December 11, 2026 effective-ABC preprint states the inequality

    C <= max(tow_6(10^15 N), rad(ABC)^(1+epsilon)),
    N = 1 + ceil(1/epsilon),

where tow_0(t)=t and tow_(j+1)(t)=2^(tow_j(t)). As of this note's date, an independent [verification report](https://math.mit.edu/~drew/abc/) marks the OpenAI EffectiveABC formal challenge as passing its checks, including kernel replay of its Lean modules. The report also explicitly says that whether the checked statements match what the paper claims is a separate question not settled by the checks. Thus this supports the formalized effective-ABC result, but is not a domain-expert review of the manuscript's prose theorem or of this Fermat–Catalan deduction. Here the tower inequality remains an imported premise, and the height deduction below has not itself been formalized.

If S<=s, set epsilon=1/s-1. Then (1+epsilon)S<=1 and, because rad(ABC)<C^S, rad(ABC)^(1+epsilon)<C. The maximum inequality therefore forces C<=tow_6(10^15 N). At the endpoint:

| Reciprocal-sum ceiling s | epsilon=1/s-1 | N=1+ceil(1/epsilon) | Conditional bound |
| :--- | :--- | :--- | :--- |
| 61/66 | 5/61 | 14 | C<=tow_6(14 * 10^15) |
| 71/78 | 7/71 | 12 | C<=tow_6(12 * 10^15) |

The first row uses the effective-ABC theorem and the published fixed-signature cutoff. The second also uses the separate n=11 preprint. The machine-check status above supports the formalized effective theorem; the second row's n=11 classification remains a preprint input not independently checked here. These tower bounds are not practical enumeration bounds.

For comparison, applying the ordinary ineffective ABC inequality at the endpoint yields only C < K C, which does not bound C. The effective constant term in the cited inequality is what makes the endpoint argument produce a finite ceiling.

## 6. What remains open in this attempt

The divisor-minimal classification leaves infinitely many prime-pair signatures (2,p,q), as well as the family (2,4,p). No argument here rules out all equations in those families. The fixed-signature sieve only removes signatures whose solutions have already been handled by cited results. The conditional height estimate is astronomically large and does not give a verifiable finite computation.

The exact Fermat–Catalan list is not proved. In particular, the reductions do not eliminate signatures with all exponents at least 3. Such a sharp list would imply Beal's conjecture: a primitive solution with all exponents at least 3 is either the equality-boundary case (3,3,3), excluded by Fermat's Last Theorem, or is hyperbolic and would have to appear on the sharp list; the currently known list has no such type. No new Fermat–Catalan solution or counterexample was found in this work.

For orientation, the survey's Table 1.2 records the ten currently known primitive positive solution types (counting the base-1 family once):

| Exponent signature (p,q,r) | Bases (x,y,z) in x^p+y^q=z^r |
| :--- | :--- |
| (p,3,2), any p | (1,2,3) |
| (5,2,4) | (2,7,3) |
| (3,2,9) | (7,13,2) |
| (7,3,2) | (2,17,71) |
| (5,4,2) | (3,11,122) |
| (8,2,3) | (33,1549034,15613) |
| (3,2,7) | (1414,2213459,65) |
| (3,2,7) | (9262,15312283,113) |
| (7,3,2) | (17,76271,21063928) |
| (8,3,2) | (43,96222,30042907) |

This table is background, not a result of the present attempt. It records known examples only; it does not prove there are no others.

### Lean checkpoint

No Lean source file was written for this Fermat–Catalan result, and none of its deductions was kernel-checked. A Lean 4.36.0/Mathlib environment was located and an import-only smoke test succeeded, but that tests toolchain availability rather than any Fermat–Catalan theorem. The effective-ABC premise has a separately reported Lean kernel check as described above; that does not formalize this note's signature classification or arithmetic deductions. The requested formalization is paused. A future formalization should first encode hyperbolicity by the denominator-free inequality 2*(a+b)<a*b, formalize the one-coordinate divisor-reduction predicate, prove the finite exceptional cases, and then formalize the radical/ABC estimates under explicit hypotheses. No unverified premise or placeholder should be reported as a completed Fermat–Catalan proof.

## References

- A. Ratcliffe and B. Grechuk, “Generalised Fermat equation: a survey of solved cases,” arXiv:2412.11933v2 (2025), especially Tables 1.1–1.2 and their footnotes: https://arxiv.org/abs/2412.11933
- M. Jaswal, “New exponents for the generalized Fermat equation,” preprint page updated October 1, 2026. Its n=11 statement is used only as a separately labeled premise: https://manvirjaswal.github.io/
- B. Poonen, E. F. Schaefer, and M. Stoll, “Twists of X(7) and primitive solutions to x^2+y^3=z^7,” Duke Mathematical Journal 137 (2007), 103–158; arXiv:math/0508174: https://arxiv.org/abs/math/0508174
- OpenAI, “The abc conjecture,” fixed repository revision 2c4c41bc28c6b9ea621a8ca587988cfff55c269c; the effective inequality is used as an imported theorem: https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/preprints/The-abc-conjecture-December-11-2026/build/main.tex
- Independent formal-check report for the OpenAI ABC modules, accessed December 13, 2026: https://math.mit.edu/~drew/abc/

