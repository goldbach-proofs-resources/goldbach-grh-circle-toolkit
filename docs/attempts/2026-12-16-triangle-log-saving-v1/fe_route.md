> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# Round 18: what the functional equation adds (idea 2)

Question: the fake worlds have no functional equation (FE). Does the FE of ζ forbid the lattice
alignment of zeros (γ ∈ (2π/L)(Z + c), L = log(N/2), heights N^{1/4}..N^{1/2}) that makes S(N) ≍ N log³N?

## 1. Four things the FE gives

(a) Linear: the Γ-term of the Weil explicit formula. With a Gaussian window w of width W ≫ 1/L,
Σ_γ e^{iLγ} w(γ) = ∫ e^{iLt} w(t) dN(t), N(t) = θ(t)/π + 1 + S(t). The θ'(t)/π part is a smooth
function at frequency L and contributes O(W log t · e^{-W²L²/4}). Everything else is −iL ∫ S w e^{iLt},
i.e. (contour shift under RH) the prime powers near N/2. The fake worlds copy this term exactly
(their zero counting has the Riemann–von Mangoldt density). Nothing new at frequency L.

(b) Riemann–Siegel: Z(t) = 2 Σ_{n≤√(t/2π)} n^{-1/2} cos(θ(t) − t log n) + O(t^{-1/4}) is real and locally
band-limited with bandwidth Ω = ½ log(t/2π), and its zeros saturate the bandwidth (density Ω/π).
A Beurling zeta has no such short representation.

(c) The Gram skeleton. Put Φ(t) = Lt − 2mθ(t). From θ(γ_k) = π(k − 3/2 − S(γ_k)) (counting convention
N(γ_k) = k − ½), exactly:

    e^{iLγ_k} = (−1)^m e^{−2πi m S(γ_k)} e^{iΦ(γ_k)},    Φ'(t) = L − m log(t/2π) =: ω(t).

Take m = round(L/log(t/2π)). At the heights t_m = 2π(N/2)^{1/m}, ω = 0 and Φ is flat over
|t − t_m| ≲ √(2t_m/m): the Gram points themselves line up with the lattice. There the window coherence
is |mean e^{−2πimS(γ)}| =: c_m. Away from t_m, alignment needs S(γ_k) ≡ Φ(γ_k)/(2πm) + const (mod 1/m)
along the window ("locking" of S to a drifting line).

(d) Rigidity (Hamburger 1921): an ordinary Dirichlet series with ζ's FE (finite order, one pole) is cζ.
With an Euler product this fixes the primes. As an axiom it does not define a weaker world between the
fake worlds and the real one: its strong content is "the integers are 1, 2, 3, …" (Poisson summation),
which is route 2; Round 13 showed the resonance passes through that structure (Möbius split) unchanged.

## 2. Does the bandwidth (b) forbid alignment? No.

Construction. For t below t_2 one has L > 4Ω. Move each zero πk/Ω of sin(Ωt) to the nearest lattice
point (2π/L)(j + c): the shift is ≤ π/L < π/(4Ω), a Kadets-1/4 perturbation, so {e^{iλ_k x}} is a Riesz
basis of L²(−Ω, Ω) and the generating function is a real entire function of exponential type Ω with all
zeros on the lattice, of the right density, and |F|² ∈ A₂ (Kadets 1964; Pavlov 1979). So "real,
band-limited, zero-saturated" allows full lattice alignment.

Sampling constraint. If 2Ω < L, Z'² has spectrum inside (−L, L) and Poisson summation gives
(2π/L) Σ_k Z'(t_k)² w(t_k) = ∫ Z'² w over the lattice t_k. If all zeros in the window are lattice points,
Σ_γ Z'(γ)² w(γ) ≤ (L/2π) ∫ Z'² w, i.e. mean_{zeros} Z'² ≤ (1/f) · mean_{t} Z'², f = log(t/2π)/L ≤ ½.
Real zeros (fe_check.py): the ratio is 1.21, 1.18, 1.16 on [1000,2000), [3000,5000), [7000,10^4)
(Gonek's Σ|ζ'(ρ)|² ~ T log⁴T/24π gives mean log³T/12 over zeros; the leading-order continuous mean of
|Z'|² = |θ'ζ + ζ'|² is also ℓ³/12, so the ratio should tend to 1, and the measured ratio does decrease
slowly). Allowed: ≥ 2. Satisfied with room. No obstruction.

## 3. The built-in alignment (c), measured

S(γ_k) from the 10142 real zeros below 10^4 (mean 0.000, range [−0.85, 0.95]):

| band | var S | c_1 | c_2 | c_3 | e^{−2π² var} | e^{−8π² var} |
|---|---|---|---|---|---|---|
| [14, 100) | 0.033 | 0.471 | 0.110 | 0.109 | 0.518 | 0.072 |
| [100, 300) | 0.054 | 0.308 | 0.048 | 0.105 | 0.347 | 0.015 |
| [300, 1000) | 0.067 | 0.215 | 0.008 | 0.058 | 0.266 | 0.005 |
| [1000, 3000) | 0.078 | 0.180 | 0.026 | 0.017 | 0.216 | 0.002 |
| [3000, 10^4) | 0.087 | 0.145 | 0.008 | 0.013 | 0.181 | 0.001 |

(c_2, c_3 in the top bands are at the noise level 1/√count ≈ 0.01.) Selberg: var S ~ (1/2π²) log log t,
so c_m ≈ (log t)^{−m²}.

Detection at t_1 = πN (Gaussian window W = √(t_1/2), 400 random N per row), mean |A|² where
A = Σ w(γ) e^{iLγ}/Σ w(γ):

| N | at t_1 | at 0.85 t_1 | at 0.93 t_1 | at 1.07 t_1 | random level |
|---|---|---|---|---|---|
| 600–1000 | 0.0308 | 0.0109 | 0.0079 | 0.0072 | 0.0118 |
| 1500–2500 | 0.0217 | 0.0065 | 0.0044 | 0.0042 | 0.0065 |

The excess at t_1 (≈ 0.02 and 0.015) matches c_1² for those heights (0.03–0.02). So the FE does create
an alignment of its own, exactly where (c) predicts, with the strength the spread of S allows.
The resonant band N^{1/4}..N^{1/2} contains only t_3, t_4, … (t_2 = 2π√(N/2) sits just above it), where
c_m ≈ (log t)^{−m²}: negligible.

## 4. Verdict on idea 2

- The FE's own alignment is harmless: it sits at the special heights t_m and is damped by S.
- The dangerous alignment (the lattice worlds) is "S locked mod 1/m along a drifting line in one window
  of length √t". Everything known about S (Selberg's central limit theorem, moments, short-interval
  versions) is an average over t; one window per N has measure → 0 and is invisible to them. Through (a)
  the locking is again the prime-power sum near N/2.
- Bandwidth (b) cannot forbid alignment (Section 2); rigidity (d) is the integer structure of route 2.
So idea 2 ends where route 2 ended. New facts it leaves: the exact identity (c), the special heights
2π(N/2)^{1/m} with measured damping, and the sampling constraint with its real-zero ratio ≈ 1.2.
