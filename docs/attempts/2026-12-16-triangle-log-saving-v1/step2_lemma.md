> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# Step 2 as five lemmas (draft, Rounds 63–72)

Source: a pasted writing plan of 2026-12-10 (lemmas 2.0–2.4), with the changes marked below. Status markers as in
step1_lemma.md: [Proved], [Argument], [Numerics], [Open]. Numbers quote rs_maier.md §14–§21; every number names its
class (independent phases on T^K, or completely multiplicative phases on the subtorus Λ^⊥).
Round 73 note: every C-sum quoted here before Round 73's finding is the program's form, with the phase and the modulus
derivatives of the a_n together. Parts read as "carried by n = 1 (the Gram term)" or as head atoms may be mostly
modulus; see remark (v″) of Lemma 2.0*.

## 0. Setting and target

Phases φ ∈ T^K, a_n = e^{iφ_n}; head h = (φ_n)_{n ≤ n₀}, tail ξ = (φ_n)_{n > n₀} (here n₀ is the head size, written n_h in blueprint.md; the
zero count of the RS model, also n₀ elsewhere, is n_z in Lemma 2.0). Piece energies X_J = abs(W̃_J)²,
PE = Σ_J X_J, cutoff Φ̃ = χ Φ (step 0, χ defined by the overlap of the head with the template family, §14.3, §15.1).
Herbst is run on the tail torus T^{K−n₀} for each fixed head, with the tilted measures dμ_{λ,h} ∝ e^{λ Φ̃} dξ,
0 ≤ λ < λ* = 2/b. What step 2 must give, uniformly in the heads with χ > 0:

    E_{λ,h} [ Σ_{J ≠ J'} ⟨∇_ξ X_J, ∇_ξ X_{J'}⟩ ] ≤ C₂ E_{λ,h} [ Σ_J abs(∇_ξ X_J)² ] + (higher-order terms),

so that with step 1 (the within-piece part) E_{λ,h} abs(∇_ξ Φ̃)² ≤ b E_{λ,h} Φ̃ with b independent of K.

## Lemma 2.0 — condition on the head [Proved as a reduction; inputs (A), (B), (C) open]

Notation: μ_h the uniform measure on the tail torus T^{K−n₀}, Φ̃_h(ξ) = Φ̃(h, ξ), n_z the number of zeros counted by
the window energy, E_{λ,h} the tilt of μ_h by e^{λΦ̃_h}.

**Lemma 2.0.** Suppose that for some constants b, C_B, r (independent of K) and every head h:
(A) [tail self-bounding] E_{λ,h} abs(∇_ξ Φ̃_h)² ≤ b E_{λ,h} Φ̃_h for all 0 ≤ λ < 2/b;
(B) [conditional mean] E_{μ_h} Φ̃_h ≤ C_B n_z;
(C) [tail stability] if Φ̃(h, ξ*) = y then Φ̃(h, ξ) ≥ y/2 for all ξ with abs(ξ − ξ*)₂ ≤ r √(K − n₀) (root mean square
per coordinate at most r).
Then Φ̃(h, ξ) ≤ C n_z for every (h, ξ), with C = 3C_B + 6 (b/n_z)(K − n₀) log(c₀/r), c₀ = √(2π/e) ≈ 1.52.

Proof. Fix h. The uniform measure on a torus satisfies the log-Sobolev inequality Ent(f²) ≤ 2 E abs(∇f)²
(constant 1 per circle, tensorized). Herbst: d/dλ (H(λ)/λ) = Ent(e^{λΦ̃})/(λ² E e^{λΦ̃}) ≤ ½ E_{λ,h} abs(∇_ξ Φ̃)²
≤ (b/2) H′(λ) for H(λ) = log E_{μ_h} e^{λΦ̃_h}, so H(λ) ≤ λ EΦ̃_h/(1 − λb/2) and
μ_h(Φ̃_h ≥ EΦ̃_h + x) ≤ exp(−x²/(2b(EΦ̃_h + x/2))). If Φ̃(h, ξ*) = y, (C) gives μ_h(Φ̃_h ≥ y/2) ≥ vol of the ball of
radius r√d in T^d (d = K − n₀), which is ≥ (r/c₀)^d up to a factor polynomial in d (Stirling: the ball has volume
(2πe r²)^{d/2}/√(πd) against (2π)^d for the torus). With V = d log(c₀/r) + O(log d) and x = y/2 − EΦ̃_h this forces
x² ≤ 2bV(EΦ̃_h + x), so x ≤ 2bV + √(2bV EΦ̃_h) and y = 2(EΦ̃_h + x) ≤ 3EΦ̃_h + 6bV. Insert (B). ∎
Remarks. (i) No union over head cells is needed: the argument runs for each h separately, so the head costs no
entropy at all. (ii) With b ≈ 270 α² m (m = n_z/K) we have b/n_z ≈ 270 α²/K, so the second term of C is
≈ 1600 α² log(c₀/r), independent of K: a large constant, which is all the task needs.
Interface condition for step 3 (pasted note, Round 66): the stability radius r in (C), measured as root mean square
per tail coordinate, must be a constant independent of K. If step 3 only gives an r shrinking with K, log(c₀/r) grows
and so does C. Round 38 measured that maximisers keep half their alignment under perturbations of size 0.25/α per
coordinate (t = 10³ … 3·10⁴), which is of this kind. Remark: a pointwise self-bounding inequality would give it at
once (abs(ΔΦ) ≤ √(bΦ)·abs(Δξ)₂ ≤ Φ/2 for abs(Δξ)₂ ≤ √(Φ/b)/2, i.e. r ≈ 1/(33α)), but self-bounding holds only in
the tilted mean, so step 3 needs its own argument. The radius may shrink like 1/α (Round 38: r ≈ 0.25/α, so
log(c₀/r) ≈ log(6α)); that is one source of the (1 + log α) factor in the bookkeeping and is consistent with the
final N log²N (log log N)³. What is not allowed is a radius that shrinks with K. (iii) Relations among head coefficients (1·4 = 2·2, 1·6 = 2·3, …) are constants for
fixed h: they enter (B) and not (A). (iv) χ need not be a function of the head; (A)–(C) are statements about
Φ̃ = χΦ on each tail torus, with χ's transition handled in (A) as in §14.3 (abs(∇_ξ χ) bounded by the transition
width).
Status of the inputs: (A) is Lemmas 2.1–2.4 plus step 1; (C) is step 3; (B) needs a bound uniform over all heads,
for which the route is the non-centered Kac–Rice formula: for fixed h the local function is the deterministic head
sum m_h(v) plus the tail, which is close to Gaussian with variance 2(H_K − H_{n₀}); the energy is a two-point Kac–Rice
integral whose density depends on m_h smoothly, and m_h is bounded (abs(m_h) ≤ 2 Σ_{n≤n₀} n^{−1/2}), so the bound is
uniform in h with a constant depending on n₀. As K grows the tail variance grows like log K and the head's
influence shrinks (the expected first correction is of order abs(m_h)²/(H_K − H_{n₀})). [Open]
Data (rs_maier.md §21, independent phases, 8 heads × 40 tails): with the head
fixed, the cross-piece sum of the tail gradient is zero within ± 0.003 at K = 399 and 599 (all of the C-sum sits in
n ≤ 16, in fact in n = 1, the Gram term); E[PE | h] varies by ± 2% (K = 399) and ± 1% (K = 599) between random
heads; ρ_E with the head fixed is 1.29 ± 0.10 and 1.09 ± 0.09 at α = 1.06 (no K-dependence within errors), and the
energy part that remains is not seen in the tail gradient. Worst heads (§22.1, K = 199): sweeping the Gram phase φ₁
moves E[PE | h] by 3–6%; a coordinate ascent in the 16 head phases reaches +8% over random heads (validated on fresh
tails), at heads that are not template-like. So the bound E[Φ | h] ≤ C n_z holds with C ≈ 1.1 times the mean at the
heads found, without a head-level cutoff; φ₁ is best treated as its own coordinate (the Gram phase).
Choice of n₀ [corrected, Round 68]: the earlier text said a fixed n₀ ≈ 16 suffices because relations with all numbers
below about K/7 carry nothing in the measured profile. That profile is a signed sum; the coefficients of those
relations are individually large (rs_maier.md §26.5), and with n₀ fixed the coherent tail gradient passes the
self-bounding allowance near K ≈ 3·10⁷ (§26.5–26.7). A head that repairs (A) must be n₀ ≳ K/(log K)², and then (B)
carries the difficulty (Gram-dominated heads, §26.7). Open which way to go; see Lemma 2.3.

## Lemma 2.0* — projected, truncated, head-weighted [Argument, Round 73, to be reviewed; inputs open]

Replaces the head conditioning of Lemma 2.0 and the sup of route (ii) in Lemma 2.3. Notation: μ the uniform measure on
T^K; Λ the exact relations (Σ k_n = 0, Π n^{k_n} = 1), Λ^⊥ = M the subtorus; P = P_Λ Φ̃ the coset mean,
P(φ) = E_{v ∈ Λ^⊥} Φ̃(φ + v), which is the projection on the Fourier modes in Λ and commutes with every ∂_n; ζ the target
point (on M, χ(ζ) > 0), so P(ζ + g) = P(g). For radii r_n > 0 let E = {g: abs(g_n) ≤ r_n for all n} and
V = Σ_n log(π/r_n) + O(log K) = −log μ(E).

**Lemma 2.0*.** Let S′ ≥ 0 and Ψ = (Φ̃ − P + S′)₊. Suppose
(A*) E_λ abs(∇Ψ)² ≤ b E_λ Ψ for 0 ≤ λ < 2/b, E_λ the tilt by e^{λΨ}; here ∇Ψ = 1{Ψ > 0} (I − P_Λ)∇Φ̃, the atom-free
gradient;
(C*) Φ̃(ζ + g) ≥ Φ̃(ζ)/2 for every g ∈ E.
Then, with S′ = 2 sup_{g ∈ E} P(g) − P(0),
    Φ̃(ζ) ≤ 4 sup_{g ∈ E} P(g) − P(0) + 3 E_μ (P − Φ̃ − S′)₊ + 6bV ≤ 4 sup_{g ∈ E} P(g) + 3 E_μ Φ̃ + 6bV.
Proof. Herbst as in Lemma 2.0: μ(Ψ ≥ EΨ + x) ≤ exp(−x²/(2b(EΨ + x/2))). Put Y = Φ̃(ζ), y = Ψ(ζ) = Y − P(0) + S′
(if y ≤ 0, Y ≤ P(0) and there is nothing to prove). For g ∈ E, by (C*) and the choice of S′,
Ψ(ζ + g) ≥ Y/2 − P(g) + S′ ≥ Y/2 + sup_E P − P(0) = y/2, so μ(Ψ ≥ y/2) ≥ μ(E) = e^{−V} and, as in Lemma 2.0,
y ≤ 3 EΨ + 6bV. Since E(Φ̃ − P) = 0, EΨ = S′ + E(P − Φ̃ − S′)₊, and (P − Φ̃ − S′)₊ ≤ P with EP = EΦ̃. ∎
Remarks. (i) Against Lemma 2.0: no head is fixed, and every exact relation (head-internal, mixed, tail) leaves (A)
through the projection, which removes exactly the modes that are the same in every piece; what is left of the
cross-piece sum is the near-atom density of Lemma 2.2. Round 68's failure (coherent atoms passing the allowance at
K ≈ 2–3·10⁷) is the slope of the C-sum against the stretch length, i.e. the atoms, and is removed by construction. (B)
uniform over heads (Gram-dominated heads at about log K times the mean, §26.7) is not needed: only E_μΦ̃ and the
subtorus mean P(0) enter.
(ii) Against route (ii): Ψ = PE − P + sup P needed the sup over all cosets only to be nonnegative; the positive part,
with S′ taken from the local sup, removes it. Coset means enter only through P(0), sup_E P (the cosets met by the volume
set around ζ) and the average E(P − Φ̃ − S′)₊ ≤ EΦ̃.
(iii) The volume set may be weighted: with r_n = r √(n/K), V = K log(π/r) + K/2 + O(log K) (Σ_n log(K/n) = K + O(log K)),
so 6bV/n_z ≈ 1600 α² (log(π/r) + ½), still independent of K. Small numbers are then nearly frozen: (C*) is easier than
(C) (the twist moves F by Σ r_n²/n = r² in mean square, against Var F ≈ 2 log K, a relative r²/(2 log K) → 0), and the
local wall sup_E P only sees relations with large numbers.
(iv) The local wall at first order (rs_bridge_wall.py, count coefficients of rs_ktable.py, r = 0.25, d = 1.54 and 4):
the largest increase of the coset mean over E is at most Σ_{X_k < 0} abs(X_k)(1 − cos(min(π, Σ abs(k_n) r_n))):
0.0002, 0.0002, 0.0002, 0.0001, 0.0001 at K = 100, 200, 400, 800, 1600 (d = 1.54), falling, almost all from numbers
≤ 20; the global sup at first order (2 abs(negative part)) is 0.035 … 0.126 and the unweighted set (r_n = r) 0.008 …
0.029, both growing. The negative coefficients sit on relations among small numbers, which the weighted set does not
move; dephasing the positive ones only lowers the coset mean.
(v) Measured for (A*) (rs_ctail_fit.py, K = 10⁶, PE units): the atom-free part of the C-sum is its intercept against the
stretch length (the atoms give the slope): tail O 0.003 ± 0.003 (0.0025 ± 0.0022 with K = 10⁷), PE 0.009 ± 0.004, D
−0.001 ± 0.001; the head part of O is 0.39, 1.47, 4.65 at 10⁵, 3·10⁵ pieces and the whole window, linear through about
0 (± 0.1), i.e. head-internal atoms, which the projection removes. Against the allowance 1.37–1.8 the atom-free parts
use at most about a tenth.
(vi) Open: (A*) needs the near-atom density bound of Lemma 2.2 (Shiu-type counting) and the tilt estimate of Lemma 2.4;
(C*) is step 3 for the weighted set; E_μΦ̃ = O(n_z) (two-point Kac–Rice on T^K) and P(0) = O(n_z) (the subtorus mean,
measured flat in K for O); the step-0 cutoff χ is unchanged. The local wall needs a bound beyond first order; coset
means for weighted twists g_n = ±r √(n/K) are cheap to measure at K = 10⁴ and 10⁵.
(v′) Correction (user's review): the lemma needs Φ̃ ≥ 0, so it is for PE, and (v) must be read in PE's own terms:
C_all intercept +0.24 ± 0.51 (head +0.24 ± 0.51, tail +0.005 ± 0.006; the head's 4.35, 12.0, 40.8 at 10⁵, 3·10⁵
pieces and the window lie on a line) against PE's limit 1.8: central 13%, 2σ upper 1.26, not "about a tenth".
(v″) Phase versus modulus (Round 73, rs_maier.md §32.33 end). The C-sums of (v) and (v′), like every C-sum from §15
on, are the program's form: the C-sum of the complex amplitudes c_n A_n, i.e. of the phase derivative 2 Im(c_n A_n) and
the modulus derivative 2 Re(c_n A_n) together. Herbst on T^K uses the phase derivative only. In phase-only form at
K = 10⁴ and 10⁵ the atom-free part is about 0 on every coset type measured, and the head's slopes vanish except T^K's
exact atoms (window 0.10 → 0.45, ×4.5 for the decade, the K/H⁴ law). The program's head slopes are modulus
derivatives; on M at K = 10⁵ they reach 24.7 at the window. So the head part of (v) (0.39, 1.47, 4.65) and of (v′)
(4.35, 12.0, 40.8) is probably modulus too, and (v′)'s 0.24 ± 0.51 is not the quantity (A*) needs; rule H's K = 10⁶
run measures the phase-only intercept there. The tail numbers of (v) match Round 68's phase atoms (×1.11 ± 0.09) and
stand. [Measured, rule H at K = 10⁶: T^K's head is 4.11, 11.6, 39.2 in the program's form and 0.18, 0.89, 2.69 in
phase form, so the old numbers were modulus; the phase-only intercept is −0.10 ± 0.07 on T^K and within ± 0.03 on
hm:16, hm:128 and M, same as T^K, not growing from 10⁴ to 10⁶ (slopes ≤ 0.02 ± 0.02 per decade), fiber metric alike.
The cross-piece part of (A*) holds as far as measured.]
(vi′) The tilt (user's review), the weakest link: E[e^{λR} | c] ≈ exp(Kλ² v(c)/2) with v(c) the per-piece variance of
R in the coset c, so for λ near 2/b the tilted measure concentrates, exponentially in K, on the cosets with the largest
cumulant of R; under it the cross terms between modes k and k + μ, μ ∈ Λ (same frequency), are not removed by
Parseval, and (A*) needs the near-atom density per coset, for abs(Σ_{μ∈Λ} X̂_{k+μ} e^{iμ·c})² rather than Σ abs(X̂_k)².
The fixed-head Lemma 2.0 has the same gap on the tail cosets (Lemma 2.4's piece-by-piece argument does not see it). An
ℓ¹ bound over Λ-orbits loses the first-order growth (∝ H²) unless the orbit sums saturate as the subtorus offset does;
Herbst inside ζ's coset M for R avoids the reweighting but is the M route (templates on M). Measurable: v(c) and the
atom-free C-sum on structured cosets against T^K.
(vi″) Scope (user's review): 2.0* bounds points of M, which is what the chain needs (ζ's window configurations are the
origin of the absorbed coordinates); B4 and B6 of blueprint.md use no configuration outside M.
(iv′) The local wall measured (W4, W5; rs_maier.md §32.33 end, rule written before the runs): weighted twists of M
(r = 0.25 with s_n plus, alt and two random sign sets; r = 0.5 random) raise the coset mean by at most
+0.0006 ± 0.0012 n₀ at K = 10⁴ and +0.0032 ± 0.0012 at K = 10⁵ (the placebo's size); max-t +0.50 and +2.79 against
99% points 4.35 and 4.90; not growing from 10⁴ to 10⁵. These are five points of E: they bound sup_E P from below, and
at them P does not exceed P(0) beyond the noise (corrected after the user's review; first written "sup_E P ≈ P(0) as far
as measured"). The upper bound is (iv), at second order in g: conjugating every phase reflects each piece, so P is even
at M up to the window's asymmetry and has no linear term at ζ. Open there: the energy's own relation coefficients (the
table is the count's), relations beyond the table, and the odd part (test O1, rs_maier.md §32.33 end). Random weighted twists
lower the mean (−0.4 … −0.8%; −2.9% at r = 0.5), unweighted random twists by 8%; first order's 10⁻⁴ is below the
resolution.
(vi‴) The tilt, worked further (Round 73, after W4/W5; rough — the energy's order-2 kernel κ₂, in units of the piece
energy, is not tabulated). Since E[R | c] = 0 and the tilt per piece is small (λm ≤ 0.0074/α²),
E[e^{λΨ} | c] ≈ e^{λS′} exp(λ² Var(R | c)/2), Var(R | c) = Σ_χ F_K(ω_χ) abs(Σ_{k∈χ} X̂_k e^{ik·c})²,
F_K(ω) = abs(Σ_J e^{iωu_J})². On M the piece-level relative sd of PE is about 1.1 (window sd/mean 1.05% and 1.13% over
about 10⁴ pieces at K = 10⁴, 10⁵), so at λ = 2/b the log-weight is about 1.6·10⁻⁵ K/α⁴ times Var(R | c)/Var(R | M).
The coset torus has dimension K − π(K) − 1; the tilt moves a coordinate only where the log-weight depends on it by
more than about 1. Relations among large numbers each carry far less and stay nearly uniform; for them Parseval still
removes the cross terms, up to a linear response. The defects c_μ = μ·φ of relations among the smallest numbers, which
every piece feels, can be pinned: Var(R | c) depends on c_μ through pairs of order-2 modes with the same ratio (for
1·6 = 2·3: e_6 − e_3 with e_2 − e_1, e_6 − e_2 with e_3 − e_1), log-weight about 5·10⁻⁵ K κ₂²/(α⁴ √(abcd) H²); for
1·6 = 2·3 it passes 1 somewhere near K ~ 10⁶–10⁸, depending on κ₂. So (vi′)'s "concentrates on the cosets with the
largest cumulant" overstates it: the per-coset near-atom density is needed with the small-number defects pinned, not
for every coset. Where they are pinned, exploratory (rs_cosetvar_an.py on W4/W5, not pre-registered, 30 configurations
per coset, bootstrap 95%): Var(PE | M + g)/Var(PE | M) over the stretch is 0.86–1.23 for every class at K = 10⁴ (all
intervals contain 1); at K = 10⁵ 0.73 [0.63, 0.95] for mt:2:2:π (defects of the numbers with v₂ = 2 at π), 0.72
[0.62, 0.96] unweighted random, 0.78 [0.69, 0.97] weighted random (seed 12), 0.84–1.00 the rest; O alike. M, with
every defect 0, has the largest coset variance at 10⁵, so the pinned values are probably ζ's own. The unpinned
relations add a linear response (λ²/2) Σ_μ V̂(μ) Ĉ(μ) (Fourier coefficients at μ of Var(R | c) and of the gradient
energy), which grows like K/H⁴ with a constant about (λm)² κ₂² ≈ 5·10⁻⁵ κ₂²/α⁴ times Round 68's: far out
numerically, but not K-independent.
Variant without pinning, 2.0* on a fiber: F = {φ: μ·φ = 0 for every relation μ among numbers ≤ n₁}, with coordinates
θ₀, ψ_p (p ≤ n₁) for the head (φ_n = θ₀ + Σ_p v_p(n) ψ_p; Λ_{n₁} is saturated, so the head part is a torus of
dimension π(n₁) + 1) and φ_n for n > n₁, Haar measure, log-Sobolev constant 1 in these coordinates. F contains M and ζ
and is a union of M-cosets, so E_F(Φ̃ − P) = 0 and the proof of 2.0* goes through on F with V_F ≤ V. On F the tilt
can pin only relations with a number above n₁ (√(abcd) ≥ n₁): none once n₁ ≳ 5·10⁻⁵ κ₂² K/(α⁴ H²). That is the same
K/log²K as Lemma 2.0's head, but the head is not fixed — its prime phases stay free — so E_μΦ̃ becomes E_FΦ̃, the
mean over head-multiplicative configurations (near the subtorus mean, flat in K for O; PE to be measured), and the
linear response is cut to relations above n₁ (weights summing to about 1/n₁ up to logarithms). New input: (A*) on F,
whose gradient includes the head directions θ₀ and ψ_p; their coherent parts are coset-mean gradients, which the
projection removes as on T^K. [Test F, Round 73, K = 10⁴: the within ratio on F is 1.30–1.48 times T^K's unit for
n₁ = 16 … 4096 (single coordinates 1.27–2.75), and on M in its own coordinates (θ₀, ψ_p for all p ≤ K) 1.155
against 3.26; the head directions are far from incoherent (measured/toy 0.07–0.38), b·V on M is 0.14 of T^K's
(radius factor left out). M's K-trend open.] [Rules FK and FK-M, Round 73, K = 10⁴, 3·10⁴, 10⁵ (64, 16, 8
configurations): on M the lemma's second term 6 b_M V_M/n_z is 268, 249, 233, Q_M(10⁵) = 0.870 [0.858, 0.881], falling,
while b_M itself grows 38% over the decade and V_M/n_z falls about as 1/ln²K. Against T^K's unit the ratio is undecided
(0.92 [0.85, 1.04]) only through one indep cluster configuration at 10⁴; trimmed or by medians it falls. Whether b_M
stays below ln²K is open, and case (c) still needs its rare-event bound on M as on T^K.] [Rule KR, Round 73: b = β m with
m the zeros per piece, so the term is (c₁ + ½) β/ln K and needs β = O(ln K). Up to K = 10⁷ (short stretches, 1000
configurations per K) M's density of small θ₀ velocities, which follows β_M from 10⁴ to 10⁵ within 1.4%, grows 13.9%,
9.7%, 7.7% per decade, like (ln K)^0.5 with a falling exponent; if β_M follows, the term falls like (ln K)^(−1/2). β_M
itself beyond 10⁵ and the pair part are not measured. On the lemma's torus (θ₀ free, Haar) φ mod π is uniform given v
at every point, so the one-point crossing law (1/π)|v| p(v) is exact for the main part; the samples fix a₁ = 1 (θ₀ = 0,
as for ζ, whose phase is θ(t)) and averaging over x reproduces that law within 1% at K = 10⁴ … 10⁷: θ(x) takes θ₀'s
role given equidistributed prime phases. For ζ the joint equidistribution of θ(t) with the prime phases t log p is the
remaining step, part of ζ covering M.]
[Rule KR step 2b, Round 73: β_M measured directly at K = 10⁶ on 400 short stretches is 122.46 [120.66, 124.41]; 6X
= 205 against 233 at 10⁵, and β_M/ln K is 11.0, 9.9, 8.9 at 10⁴, 10⁵, 10⁶. Its growth over the decade, ×1.06–1.08,
is no faster than the proxy's ×1.097: inside the registered ±3%, but 1.3% above the lower edge, so provisional until
400 more stretches. The near-collision bins add 0.4 of the 6.4 points of growth. Not shown: the pair part's law,
case (c), and β_M beyond 10⁶ other than through the proxy.]
[Final, 800 stretches per K: β_M(10⁶) = 122.95 [121.46, 124.47], the whole interval inside the band; 6X = 205.7;
β_M follows the proxy to 10⁶, with β_M/proxy falling 1.4% per decade.]
[Correction, Round 73 (open_items.md §5): the pointwise line does not need ζ to cover M. Lemma 2.0's conclusion holds at
every point with χ > 0 and (C), and ζ's window is one point of M; the joint equidistribution of θ(t) with t log p
would be needed only by a route that averages over heights, such as candidate (i).]
Test that decides both forms: the C-sum split (intercept against stretch length, rs_ctail_fit.py) on configurations
multiplicative for n ≤ n₁ and independent above, against T^K, at K = 10⁴, 10⁵, 10⁶; and Var(PE | c_μ) as one small
defect is turned (a_6 alone by δ) to locate the pinned value. [Done at 10⁴ and 10⁵ (rule H, phase-only form): within
1.8 and the same as T^K for hm:16, hm:128 and M, in both metrics; 10⁶ running. Test V, on where the pinning goes:
mixed at 10⁴, void at 10⁵ by its placebo; the paired defect classes all below M. With Lemma 2.4* the pinning matters
only where (A*_c) fails.]
(vii) [Corrected, Round 73.] First written: "the sup over cosets — T7′, flips by π of blocks of small numbers — is not
an input of this bridge; those twists lie far outside E. If 2.0* stands, T7′'s worst case describes the coset
landscape but carries no load." It is not an input of the volume step, but through the tilt it is an input of (A*).
On a coset c, Ψ's mean is S′, while its gradient grows with the coset's energy level: by step 1 the within-piece part
is about b₁P(c). And the tilt prefers high-energy cosets (weight about exp(λ² Var(R | c)/2), Var(R | c) ≈ 1.2 P(c)²/K).
So (A*) needs b₁(1 + C_c)P(c) ≲ b S′ on the cosets the tilt reaches: T7′'s bounded form, with any constant, since S′
can be raised at a linear cost (Y ≤ P(0) + 2S′ + 3E(P − Φ̃ − S′)₊ + 6bV). Lemma 2.0** (ratio form) needs a lower
bound on coset means instead.

## Lemma 2.0** — the ratio form [Argument, Round 73; fails as written, remark (vi)]

Why. In 2.0*, Ψ = (Φ̃ − P + S′)₊ subtracts the coset mean, so its mean is S′ on every coset while its gradient grows
with the coset's energy level, and the tilt prefers high-energy cosets (remark (vii) of 2.0*). Dividing by the coset
mean instead makes every coset carry its own scale.

Notation of 2.0*; assume P = P_ΛΦ̃ > 0. Let Q = Φ̃/P, s ≥ 1 and Ψ₂ = P(0)(Q − 1 + s)₊. On every coset E[Q | c] = 1.

**Lemma 2.0**.** Suppose
(A**) E_λ abs(∇Ψ₂)² ≤ b E_λ Ψ₂ for 0 ≤ λ < 2/b, E_λ the tilt by e^{λΨ₂};
(C*) Φ̃(ζ + g) ≥ Φ̃(ζ)/2 for every g ∈ E;
(W) P(g) ≤ (1 + w)P(0) for every g ∈ E (the local wall).
Then Φ̃(ζ) ≤ (1 + w)(3(s + 1)P(0) + 6bV) − (s − 1)P(0).
Proof. Put Y = Φ̃(ζ) and y = Ψ₂(ζ) = Y − P(0) + sP(0) (ζ ∈ M, so P(ζ) = P(0)). For g ∈ E, by (C*) and (W),
Ψ₂(ζ + g) ≥ P(0)(Y/(2(1 + w)P(0)) − 1 + s) ≥ y/(2(1 + w)), the last step because s ≥ 1. So
μ(Ψ₂ ≥ y/(2(1 + w))) ≥ e^{−V}, and Herbst as in Lemma 2.0 gives y/(1 + w) ≤ 3EΨ₂ + 6bV. Finally EΨ₂ ≤ P(0)(EQ + s)
= (s + 1)P(0), since Q ≥ 0 and EQ = E E[Q | c] = 1. ∎
Remarks. (i) ∇Q = (∇R − (R/P)∇P)/P with R = Φ̃ − P and ∇R = (I − P_Λ)∇Φ̃, so the atoms enter only through (R/P)∇P.
Inside a coset E(R/P)² ≈ 1.2/K (the window's relative variance; relative piece sd 1.1, measured), so their share of
the C-sum is about 1.2 C_atoms/K, which falls if the atoms grow like K/H⁴. [Wrong, Round 73, user's review: 1.2/K is
the untilted size. Herbst needs (A**) for λ up to 2/b, where the tilted mean of Ψ₂ is of order y ≈ 6bV, so R/P is in
the hundreds; there the term is P(0)²(R/P)²abs(∇log P)² ≈ Ψ₂² abs(∇log P)², quadratic in Ψ₂, and it stays below bΨ₂
only if abs(∇log P)² ≲ b/(2y) ≈ 1/(12V) ≈ 1/(36K). See (vi).]
(ii) On the coset c, ∇Ψ₂ is P(0)/P(c) times the coset's own normalized gradient, and Ψ₂'s mean is about sP(0) on every
coset. With step 1, (A**_c) holds if b₁(1 + C_c)P(0)/P(c) ≤ b s (C_c the coset's atom-free C-sum). So it needs a lower
bound P(c) ≥ b₁(1 + C_c)P(0)/(bs) on the cosets the tilt reaches; any fixed ratio is absorbed by s, at a linear cost
in the bound. By Lemma 2.4*, a bound for all cosets suffices.
(iii) The tilt weights a coset by about exp(λ² Var(Ψ₂ | c)/2), with Var(Ψ₂ | c) = P(0)² Var(R | c)/P(c)²: relative,
not absolute variance. It no longer prefers high-energy cosets.
(iv) Of the means only P(0), the subtorus mean, enters; E_μΦ̃ drops out.
(v) Against 2.0*: the upper bound on coset means over the reachable cosets (T7′'s bounded form) is replaced by a
lower bound. Measured coset means lie −8% … +13% around P(0) on the cosets measured (weighted and unweighted twists,
blocks, single defects; rs_maier.md §32.33 end). A lower bound is the natural input to prove, since the coset mean
averages over M, global phase θ₀ included. [Open]
(vi) Test RT (Round 73, existing files, rule written first; rs_maier.md §32.33 end). Over the chain's stretch every
coset mean measured is at or below M's, and single coefficients move it a lot: turning a_n by π gives
P(c)/P(M) = 0.67, 0.76, 0.83, 0.85, 0.88, 0.95, 0.985, 0.996, 0.999 for n = 2, 3, 5, 6, 10, 30, 100, 300, 1000, i.e.
ln P falls by 2a_n with a_n ≈ 0.48 n^{−0.96}. So abs(∇log P)² ≈ Σ_n a_n²/2 ≈ 0.08, a convergent sum carried by n ≤ 10,
against ≲ 1/(36K) needed: the quadratic term of (i) is 10⁴–10⁵ times too large, and the lemma fails as written.
Remark (iii)'s point stands in the data — the relative variance Var(R | c)/P(c)² equals M's within about ± 0.2 on 124
cosets (blocks, twists, single and paired defects; undecided by the rule, no sign either way), so the energy on a
coset is about its mean times one common random variable — but dividing by P is what costs ∇log P.

## Lemma 2.1 — translation structure [Argument; the error bound needs the Lipschitz lemma of step 1 in mean]

Sliding piece: for u in the window, X(u) = abs(W̃(u))² with W̃(u) = Σ_ρ G(Re ρ − u) e^{iLρ} w(L Im ρ), G the cos²
bump of half-width λ. Local function: for φ′ ∈ T^K and parameters q = (θ′, C₀),
F^loc_{φ′,q}(v) = 2 Re(e^{ivθ′} Σ_n e^{iφ′_n} n^{−1/2−iv}) + C₀, and 𝒳_q(φ′) its piece energy (same G, L, w).

**Lemma 2.1.** With ψ_n(u) = θ(u) − u log n and q(u) = (θ′(u), C0(u)):
F(u + v) = F^loc_{φ+ψ(u), q(u)}(v) + R_u(v), abs(R_u(v)) ≤ (v²/(4u)) Σ_n n^{−1/2} + abs(v) sup abs(C0′) ≤ C λ² √K/t
for abs(v) ≤ λ, and X(u) = 𝒳_{q(u)}(φ + ψ(u)) + E(u).
Proof of the first part: θ(u + v) − θ(u) − vθ′(u) = v²θ″(ξ)/2 with θ″(ξ) = 1/(2ξ) + O(ξ^{−2}); multiply out; C0 is
smooth with C0′ = O(t^{−3/4}). ∎
The energy error E(u): the smoothed W̃ is Lipschitz in F away from nearly double zeros (rs_stability.md; Lemma W′ of
step 1), so E abs(E(u)) ≤ C K^A t^{−1/2} in mean over φ, with the pair-merged form of step 1 at close pairs. [Open
in detail; routine once C1–C3 of step 1 are written.]
Slow parameters: over the window θ′ moves by l/(2t) = c/(2√t) and C0's phase p by about 0.4; both enter 𝒳_q
smoothly and are treated as slowly varying coefficients below (Lemma 2.2), not as errors. Edge pieces (u within λ
of the window ends) carry a fraction 2λ/l = O(1/K) of the energy.

## Lemma 2.2 — oscillating modes [Proved as an identity; the density bound is open]

Use the energy averaged over the partition origin, Φ_avg = λ^{−1} ∫ X(u) du over the window (sliding piece). Since
Σ_J G(x − c_J − s) G(y − c_J − s) averaged over s ∈ [0, λ) equals λ^{−1} (G ⋆ G)(x − y), this is the s-average of PE,
a translation-invariant quadratic form of the zeros; there is no piece lattice and hence no λ-resonance.
Spectral form. Let 𝒳_q(φ′) = Σ_k 𝒳̂_{q,k} e^{ik·φ′}. By Lemma 2.1 (errors aside) Φ_avg = Σ_k e^{ik·φ} λ^{−1} ∫ 𝒳̂_{q(u),k}
e^{ik·ψ(u)} du, and d/du (k·ψ(u)) = ω_k(u) = Σ_n k_n (θ′(u) − log n). For fixed head h, Parseval on the tail torus:

    E_{μ_h} abs(∇_ξ Φ_avg)² = Σ_{k_ξ} abs(k_ξ)² abs( Σ_{k_h} e^{ik_h·h} λ^{−1} ∫ 𝒳̂_{q(u),(k_h,k_ξ)} e^{ik·ψ(u)} du )².

With q frozen at the window centre this is λ^{−2} ∫ abs(Ŵ(ω))² μ_h(dω), where Ŵ(ω) = ∫_window e^{iωu} du and
μ_h = Σ_{k_ξ} abs(k_ξ)² abs(Σ_{k_h: ω_k = ω} e^{ik_h·h} 𝒳̂_k)² δ_ω is the spectral measure of the local tail-gradient
process u ↦ ∇_ξ 𝒳(φ + ψ(u)) (stationary in u for uniform tail phases). Its total mass μ_h(R) = E abs(∇_ξ 𝒳)² is the
within-piece quantity of step 1.
**Lemma 2.2.** Let ν₀ > 0. If μ_h has, on {abs(ω) ≥ ν₀/l}, a density bounded by D μ_h(R) on abs(ω) ≤ 1 (and any
size beyond), then the part of E abs(∇_ξ Φ_avg)² from abs(ω) ≥ ν₀/l is at most C(ν₀, D) (l/λ²) μ_h(R), i.e. a
constant times the within-piece level (l/λ = K pieces, each contributing μ_h(R)/λ).
Proof. abs(Ŵ(ω))² ≤ min(l², 4/ω²); integrate against the density: ∫_{ν₀/l}^1 (4/ω²) D μ_h(R) dω ≤ 4Dl μ_h(R)/ν₀,
and abs(ω) > 1 contributes ≤ 4 μ_h(R). ∎ (Slowly varying q: integrate by parts once in u; the extra terms carry
∂_u q = O(1/√t).)
What remains: the atoms and near-atoms, abs(ω) < ν₀/l. Exact relations (ω_k ≡ 0) and approximate ones
(abs(log Π n^{k_n}) < ν₀/l with Σ k_n = 0) both sit there.
Split (pasted note, Round 66): μ_h = μ_atom + μ_cont. μ_atom is the point mass at ω = 0 from the exact relations
(head and tail together); a point mass has no bounded density, so it is exactly the object of Lemma 2.3 (total mass
≲ μ_h(R)/K). μ_cont near 0 comes from approximate relations; its density at scale 1/l reduces to counting weighted
quadruples with abs(log(ab/cd)) < 1/l, i.e. products m = ab ≤ K² ≈ t/(2π) and cd in a short interval of length
≈ m/l ≈ m/√t around m. Shiu's theorem for multiplicative functions in short intervals (e.g. Σ_{x<n≤x+y} d(n)² ≪ y log³x
for y ≥ x^ε) applies at these lengths. This needs only an upper bound abs(X̂_k) ≲ sup abs(𝒦) (abcd)^{−1/2}/H_K² for the
coefficients (a bounded kernel), not the fine structure of 𝒦; whether the log³ of Shiu's bound is absorbed by the
normalisation (the total mass carries the same divisor sums) is to be checked. [Open, but elementary in kind] The
squared coefficients carry 1/H_K⁴ ≈ (log K)^{−4}, so the log³ is likely absorbed with a 1/log K margin, once 𝒦 has
a uniform bound (pasted remark, Round 67). The density hypothesis is the
statement "correlations of the gradient field are summable" of §15, now for the tail with the head fixed; measured:
the tail part of the cross-piece sum is 0 ± 0.003 at K = 399, 599 (rs_maier.md §21.1). Proving it needs the same
coefficient analysis as 2.3 (weights of approximate relations in short frequency intervals). [Open]
NA_loc from Φ_avg: NA_loc has the kernel with transform e^{−2abs(τ)} > 0 (rs_local_global.md §1); Φ_avg at frequency
L′ has the kernel with transform abs(Ĝ(τ))²/λ, which vanishes at τ = 2πk′/λ. With two piece lengths λ₁, λ₂ whose
transforms have no common zero, e^{−2abs(τ)} ≤ C Σ_i abs(Ĝ_i(τ))²/λ_i for all τ (both sides are bounded, and the
right side decays only polynomially), so NA_loc at L is bounded by C ∫ e^{−abs(τ)} Σ_i Φ_avg,i(L + τ) dτ, which the bound
for all frequencies controls. [Argument]

The rest of this section is the earlier, piece-based discussion, kept for reference.
Parseval on the tail torus (valid for any square-integrable X, no smoothness needed): the cross-piece sum is
Σ_k Σ_{J ≠ J'} k_ξ² X̂_k(h) conj(X̂_k(h)) e^{i ω_k (τ_J − τ_{J'})}, where k = (k_h, k_ξ) runs over all Fourier modes,
and ω_k = Σ_n k_n ω_n is the frequency of the mode, head part included (the head phases also move from piece to
piece by Lemma 2.1, so a fixed head does not freeze them).
- One tail coefficient (k_ξ = m e_a): the φ_a-derivative removes m = 0 (derivative lemma, §16.1); ω_k = 0 needs
  a head part with Σ k_h = −m and Π n^{k_n} = a^{−m}, i.e. a relation; otherwise the term oscillates.
- Change against the pasted plan: two tail coefficients do not always oscillate. With a head part, e.g.
  1·(2m) = 2·m (k_h = e₁ − e₂, k_ξ = e_{2m} − e_m), the total frequency is zero. These mixed relations belong to
  Lemma 2.3.
- Near-resonances ω_k λ ≈ 2πk′: the cos² pieces form a partition of unity, so the window transform vanishes at
  2πk′/λ, k′ ≠ 0; for the energy, which is quadratic, this does not suffice. The plan's device, averaging the
  partition origin s over [0, λ), turns PE into the translation-invariant form Σ κ̄(ρ − ρ') e^{iL(ρ−ρ')} with
  κ̄ = autocorrelation of G / λ, and removes all λ-structure. Check needed: the averaged energy must still control
  the NA_loc form of rs_local_global.md §1, whose kernel has transform e^{−2|τ|} > 0, while the transform of κ̄
  vanishes at 2πk′/λ; two piece lengths with no common zeros fix this. Data: changing λ by 10% (c = 2 → 2.2) left
  the K = 399 signal unchanged (§19.4), so near-resonances are not a measured problem.
- Not a numerical test: averaging the measured C-sum over s cannot change its mean (shifting the partition by s is
  the measure-preserving rotation φ_n → φ_n + s ω_n of T^K). Split by n instead (rs_maier.md §21.2): the C-sum is
  carried by n = 1 (the Gram term a_1 e^{iθ}), not by the near-resonant n = 9 or 13, which give nothing.

## Lemma 2.3 — non-oscillating modes that involve the tail [False as stated for large K (Round 68); the core]

Round 68 result first (rs_maier.md §26). With the explicit count kernel, the sum T = Σ abs(k_ξ)² κ²/(abcd) over
relations with a number > n₀ = 16 is 0.043 … 0.049 at K = 69 … 1000 and then grows (0.17, 1.0, 2.3, 5.1 at
K = 10⁴, 10⁶, 10⁸, 10¹²), because relations among numbers ≪ K have all four frequencies near θ′ and their κ tends to
κ_∞(1,1,1,1) ≈ −10 (α = 1.06). If the energy coefficients follow the count ones, the coherent tail C-sum
K T/(360 α² H⁴ f_tail) is 2·10⁻⁵ at K = 399 (measured 0 ± 0.003) and reaches the limit ≈ 1.8 near K ≈ 3·10⁷. In the
scaled variables s = θ′y, ν_n = ω_n/θ′ the kernel tends to a continuous κ_∞(ν; α) with abs(κ_∞) ≤ 10.6 for α ≥ 1
(point 2 of the note: the uniform bound is easy), but its extreme sits at ν = (1, 1, 1, 1), the smallest numbers: no
bound falling with the frequencies exists, and squares cannot cancel. The individual coefficients are confirmed by
the exact-head computation at K = 10⁴ (first order within 1% for heads M ≤ 100). Ways out, none done
(rs_maier.md §26.7): (i) a head n₀ ≳ K/(log K)², which moves everything into (B), where Gram-dominated heads
(a₁ = −1 against a multiplicative rest, local function 2 Re(e^{iθ}(D − 2))) have about log K times the mean energy at
α ≈ 1 [Heuristic]; (ii) projecting out the atoms (PE = P_Λ PE + R, Herbst for R + sup P_Λ PE), which needs the sup
over cosets of the coset mean, and the D − 2 coset is one of them; with a fixed small head only the tail-involving
atoms need to go, with first-order L¹ size O(1)·E PE, and the sup over the tail cosets is the open quantity.
Round 69 (rs_maier.md §27) [Numerics + Argument]: the Gram-dominated members are narrow resonances. A defect at a small
n over a completely multiplicative rest locks the zeros, where abs(D) is small (≈ 39% of the window, not shrinking
with K), to the lattice of frequency θ′ − log n; the energy excess sits at its Bragg frequencies L = 2j(θ′ − log n),
with a fixed width in L and a deficit beside it. Only n = 1 has its first peak in α ≥ 1, exactly at α = 1; there it
grows like 0.205 (θ′ − 2.33) n₀ (K = 69 … 399), rises quadratically from the defect-free point, and builds up with the
multiplicative range (∝ M/K). Defects at n ≥ 2 peak below α = 1. So instead of a cutoff for this family (the note's
proposal; it would have to take every coherent defect and partial structure, with a complex invariant and spread
weights), concede L-windows around the Gram harmonics 2jθ′ (half-width W ≈ j log N_def + O(1) for defects up to
N_def): the shells there cost O(N log² N log N_def) under the Selberg–Montgomery bound, since the shells near α = j
weigh j^{−2} and the window covers ≈ W/j of them. Outside the windows every defect coset measured lies below the
untwisted subtorus, so routes (i) and (ii) above no longer meet Gram-dominated members, and route (ii) needs the sup
over cosets of the coset mean at non-Bragg L, measured at the subtorus (≈ 1.4 × T^K). [Open: the NA_loc smoothing in L
must stay out of the windows; the deficit beside the peaks must be proved (jittered-lattice structure factor).]
Round 70 (rs_maier.md §28) [Argument]: the chain asks for NA_loc only in the content range T < x and only for windows
inside (0, T], where L − 2θ′(t_j) = log(2πx/t_j) > log 2π. So the energy bound of steps 1–3 is needed only for
L ≥ 2θ′ + log 2π − δ, i.e. α ≥ 1 + (log 2π − δ)/(2θ′), and the Gram resonance (L − 2θ′ ≤ 0.5) never enters; its only
way in is the tail of the weight e^{−2abs(τ)}, which a compactly supported kernel k (k ≥ 1 on [0, log 2], support in
[−δ, log 2 + δ]) removes, with Lemma 1, positivity, the error term and Montgomery's range all surviving. The
harmonics m ≥ 2 are conceded at a cost O(W N log² N) (sketch through Lemmas 3, 5, 6 of conditional_theorem.md).
The standard probe α = 1.06 of earlier rounds lies below this range at K ≤ 399 (the range starts at α ≈ 1.13–1.19
there, L − 2θ′ ≈ 1.5–1.8); so does the n = 1 Gram part of the C-sum (§21.2), measured at α = 1.06. Probes for the
chain are better placed at a fixed L − 2θ′ (e.g. 2 and 4) than at a fixed α.
Coset climb at K = 126, α = 1.25 and 1.5 (rs_cosetclimb.py): no coset above the subtorus on fresh draws.
Round 71 (rs_maier.md §29) [Numerics]: structured twists a_n = e^{iφ[p|n]} f(n) (η: p = 2, φ = π; the two with
zeros of the Euler factor on the line; p = 3, 5 flips), kernel-averaged at the chain's probes, are all at or below the
subtorus (η −0.07 … −0.11; p = 5 level), so there is no second ridge at the obvious structured points. The first-order
negative part of the coefficient table is ≈ 10% of the total and grows with K, so "sup ≤ subtorus + 2 × negative
part" is not a K-independent bound at first order. Harmonics: the second-to-first ratio of the D − 2 coset is fixed
at ≈ 0.21 (K = 126 … 399), the third ≈ 0.07; all harmonics can be conceded at a total cost O(W N log² N), since the
window around the m-th costs ∝ m^{−3} per unit width. The C-sum at the chain's probes (K = 399, kernel k, §29.5):
+0.036 ± 0.023, +0.024 ± 0.022, +0.005 ± 0.019 at L − 2θ′ = 1.54, 2, 4, against +0.056 ± 0.025 at α = 1.06; the
n = 1 Gram part falls away from the spike (paired −0.053 ± 0.020 from α = 1.06 to L − 2θ′ = 4), so the Round 63
signal was mostly the spike's edge. A residual of ≈ +0.025 ± 0.009 away from the spike stays in n ≤ 16 (the head,
handled by Lemma 2.0); n > 16 is zero within ± 0.003 at every probe.
Round 72 (rs_maier.md §30; pasted note, point "split off the zero count"). Write PE = D + O with D the diagonal part
(the ρ = ρ′ terms, D = Σ_ρ g2(ρ) e^{−2L Im ρ} w(L Im ρ)², g2 = Σ_J G_J² ∈ [½, 1] inside the window and down to ¼ in
its first and last half-piece) and O the off-diagonal part. Convention: the cross terms of a conjugate pair, exactly
2 g2 w(u)² ≥ 0 per pair, are in O; counted in D instead, the per-zero cap below would be 5.40 instead of 4.55.
**Count cap [Proved].** For the RS model on a window (any coefficients with abs(a₁) = 1, abs(a_n) ≤ 1, C0 term
included), the number of zeros in the strip abs(Im ρ) ≤ 3/2 is n₀ + O(log t), uniformly in the coefficients. Proof:
the argument principle on the rectangle [t, t + l] × [−3/2, 3/2], as for N(T) of ζ. On Im = +3/2 the term
e^{−iθ}f* dominates (abs ≥ (1 − Σ_{n≥2} n^{−2}) e^{3θ′/2} = 0.355 e^{3θ′/2}, against abs(e^{iθ}f) ≤ e^{−3θ′/2} K²/2 ≤ e^{θ′/2}
with K = ⌊√(t/2π)⌋ as the model asserts, and abs(C0) ≪ t^{−1/4}), and f* stays in the disc of radius 0.645 around ā₁,
so arg F = −θ + O(1) there; on Im = −3/2 the term e^{+iθ}f dominates in the same way. Vertical sides, by Backlund's
argument: the model is real on the real axis, F(ū) = conj F(u) (θ_c is real-symmetric, the C0 term real-analytic),
so H(z) = (e^{iφ}F(x + iz) + e^{−iφ}F(x − iz))/2 equals Re(e^{iφ}F) on the side and the argument change there is at
most π (1 + number of zeros of H in a disc); Jensen's formula in a disc of radius > 3 centred at the point Im = 3/2,
where abs(F) ≫ e^{3θ′/2}, against max abs(F) ≤ t^{O(1)} up to abs(Im u) ≈ 6, bounds that number by O(log t); zeros on a
side are avoided by moving the side by ≤ 1, at the same cost. Total (2Δθ)/2π + O(log t) = n₀ + O(log t). ∎ With crude
constants the O(log t) is about 10 log(t/2π) for the two sides together, i.e. ≈ 10% of n₀ at K = 126 and ≈ 3% at
K = 399: a K-uniform bound, not a sharp one in the computed range (review, Round 72).
Hence n_b(L) ≤ n₀ + O(log t) for L ≥ 4/3, and D(L) ≤ 4.55 n_b(L): a real zero weighs g2 ≤ 1, a conjugate pair at
L abs(Im ρ) = u weighs 2 g2 cosh(2u) w(u)², at most 9.10 (u ≈ 1.19), and both members of a pair are counted together. The note's form "D depends only on the number of real
zeros" is not right for this weight (complex zeros near u = 1 weigh up to 4.55 each), but the cap stands with 4.55.
So every coset mean of D, and every conditional mean E[D | h], is at most 4.55 (n₀ + O(log t)): route (ii) and input
(B) of Lemma 2.0 need a sup only for the off-diagonal part O. Measured, the cap is loose (D per band zero 0.83–0.89).
Measured for O (rs_maier.md §30.4–30.7): the subtorus' off-diagonal excess over T^K at L − 2θ′ = 1.54 is +0.040,
+0.039, +0.038 n₀ at K = 126, 399, 1500 (flat; ≈ 6% of E PE; 18–20% of the energy offset, the rest is in D); at
K = 1500, where the chain first uses the energy bound, every defect coset measured (n = 17 … 100, and a₁ flipped) is
below the subtorus in O; O's excess needs a multiplicative range proportional to K (share 0.12 with n ≤ 64 at
K = 1500, 0.9–1.0 with n ≤ K/2 at every K), so it lives on relations spread over all of [1, K], each with a small
coefficient (≤ 3·10⁻³ for the 46 relations with numbers ≤ 16, not growing from K = 126 to 399). For input (B),
E[O | h] moves by ±2–3% of E PE under the Gram phase at K = 399, D by about as much. Route (ii) now needs exactly
sup over cosets of the coset mean of O at the non-conceded L; there is no argument for it yet.
The text below is the earlier plan, kept with corrections marked.

Modes k ∈ Λ (Σ k_n = 0, Π n^{k_n} = 1) with k_ξ ≠ 0: pure tail relations and mixed ones. Needed, uniformly in h:

    Σ_{k ∈ Λ, k_ξ ≠ 0} k_ξ² abs(X̂_k(h))² ≤ C · E abs(∇_ξ X_J)² / K,

because a non-oscillating mode appears in all K² pairs of pieces and the within part has only K terms.
Route (from the plan): (1) in the local Gaussian model (the Kac–Rice frame of step 1) the coefficient of a
relation ab = cd is X̂ ≈ 𝒦(ω_a, ω_b, ω_c, ω_d) (abcd)^{−1/2}/H_K², with 𝒦 a fourth-order chaos kernel; likewise
for a² = bc; (2) count with divisor sums Σ d(m)²/m²; (3) compare with the data before going on: the measured cut
(relations with all numbers below about K/7 carry nothing, at K = 69, 126, 199, i.e. a fixed frequency
ω ≈ log 7 ≈ 1.95 since ω_n = θ′ − log n and θ′ ≈ log K) says 𝒦 ≈ 0 when all four frequencies exceed ≈ 2; if 𝒦
reproduces that, the remaining relations have numbers ≳ K/7, weights ≲ 7/K, and the squares fall like 1/K.
[Wrong, Round 68: 𝒦 reproduces the signed cut, but the relations below the cut are individually large; the squares
do not fall.]
Measured constraints on 𝒦 (rs_maier.md §21.3): the cut does not move when the piece length changes by 1.5×
(c = 1.6 and 2.4 at K = 199 give the same shares), so it is not the piece window; it moves with α (N_min ≈ K/8 at
α = 1.06, ≈ K/2 at α = 1.5), so it comes from the response of the zeros at the probe frequency L = 2αθ′.
Model for 𝒦 (pasted note, Round 64): F = Σ_{n ∈ {a,b,c,d}} 2 n^{−1/2} cos(φ_n + ω_n u) + G(u) on one piece, G the
Gaussian background of all other terms; each mode is small against √H_K, so E_G[X] can be expanded in the four
amplitudes, and the coefficient of e^{i(φ_a + φ_b − φ_c − φ_d)} is (abcd)^{−1/2} R₄(ω_a, ω_b, −ω_c, −ω_d), with R₄
the fourth-order response of the piece energy (zero displacements δγ = −δF(γ)/F′(γ), the phases e^{iLγ}, averaged
by Kac–Rice over G). Two numerical checks for a formula: (i) the same reduced model with the four amplitudes
enlarged, the Θ-dependence of E[X] measured and scaled back by the fourth power (several amplitudes, to see the
fourth-order regime); (ii) a band experiment in the full model: phases completely multiplicative only for n in
[x, 2x], so that exactly the relations with all four numbers in the band are aligned; the offset as a function of x
maps 𝒦 along the diagonal ω_a ≈ … ≈ ω_d ≈ log(K/x). Data to reproduce (rs_maier.md §21.3, §22.2, K = 199): the
cut does not move with λ; it is ≈ K/8 at α = 1.06, K/12 at 1.25, K/2 at 1.5, and at α = 2 the small and middle
relations carry negative weight. So 𝒦 changes sign with the frequencies, in a pattern that moves with α.
Prediction written before the R₄ measurement (Round 65) [Heuristic]. In the Kac–Rice expansion of E[X] to fourth
order in the four modes, the two-point term ∫∫ G(x)G(y) e^{iL(x−y)} ρ₂(x, y) picks up products of mode phases at x
and y, e.g. e^{i(ω_a+ω_b)x − i(ω_c+ω_d)y}; with ω_a + ω_b = ω_c + ω_d = Ω these read the background's two-point zero
structure at the shifted frequencies L ± Ω (and L ± (ω_a − ω_c), …). The background zeros have Gram peaks at
L = 2kθ′ (α = k). So a relation whose four numbers sit near n (ω ≈ θ′ − log n) should respond most when
α ≈ k ± ω/θ′ for an integer k, with either sign. At K = 199 (θ′ ≈ 5.3): 150·182 = 156·175 (ω/θ′ ≈ 0.02–0.06) near
α = 1, 2, 3; 42·60 = 45·56 (ω/θ′ ≈ 0.23–0.30) near α = 1.25 (and 1.75, 2.25…); 10·21 = 14·15 (ω/θ′ ≈ 0.43–0.57)
near α = 1.5, 2.5. This would also give the measured cut at α = 1.06 (only ω ≲ 0.1θ′, i.e. n ≳ K/2…K/8 within the
width of the Gram peak) and its non-monotone motion with α.
Single relations at true amplitude cannot be measured (Round 66, rs_maier.md §24): with the four phases on a 3⁴ grid
per background and a 4-dimensional DFT (which separates the relation mode exactly from the one-phase harmonics), the
per-background coefficient fluctuates about 500 times more than its expected mean (K = 126, 42·60 = 45·56); the
fluctuation comes from nearly merging zeros, whose contribution to the fourth derivative is large and changes sign
from background to background. The mean is a small residual, to be computed by Kac–Rice, not measured; aggregates
(the head experiment, the C-sum of the tail) are what numerics can give. A band of numbers [x, 2x] holds too few
relations (weights 5·10⁻⁴ … 1.3·10⁻³ against ≈ 0.5 for all relations) to be measurable either.
The count response, computed (Round 67, rs_maier.md §25; rs_plcount.py, rs_kcount.py) [Argument + Numerics].
Expected Poincaré–Lelong formula: E Σ_ρ δ_ρ = (1/2π) Δ E log abs(F). In the local model (independent phases,
Gaussian approximation) F(iy) is a non-circular complex Gaussian with σ²(y) = Σ_n (2/n) cosh(2ω_n y) and constant
pseudo-variance p = Σ_n 2/n, so ℓ(y) = E log abs(F) = ½ log((σ² + √(σ⁴ − p²))/2) − γ/2 (principal axes:
E log(λ₁U² + λ₂V²) = 2 log(√λ₁ + √λ₂) − log 2 − γ). By evenness in y the share of zeros with abs(Im) < Y is
ℓ′(Y)/θ′ (ℓ′(∞) = θ′ gives the total, ℓ′(0+)/θ′ the real share, Rice). This reproduces the measured shares within
1–4%, the gap shrinking with K like the non-Gaussian correction ζ(2)/H_K². A relation adds the mean
m = Σ_s (c_s e^{iω_s v} + c̄_s e^{−iω_s v}); the fourth-order part of E log abs(m + Z) is Σ_{p+q=4} D_pq m_r^p m_i^q/(p!q!)
with D_pq = ½ s₁^{−p} s₂^{−q} E[log(s₁²U² + s₂²V²) He_p(U) He_q(V)] (p, q even; radial parts in closed form; the circular
case gives −abs(m)⁴/(8σ⁴)); the coefficient C(y) of c_a c_b c̄_c c̄_d is a sum over the 8 ways to give the four symbols to
m_r or m_i, and the count with abs(Im) < Y changes by (1/π) C′(Y) per unit length. So
κ_count(a, b, c, d; α) = 2 H_K² Re C′(Y)/ℓ′(Y), Y = 1/(αθ′), explicitly.
Checks: summed over all 6973 relations ab = cd ≤ 126 at first order it predicts a subtorus count offset of
0.26–0.28 against ratio − 1 = 0.22–0.17 measured (α = 1 … 3; Round 67 compared with the logarithm, corrected in
Round 68); the first-order sum grows like 0.0089 H_K² while the measured ratio stays ≈ 1.21–1.24 up to K = 10⁴, and the
head computed exactly (all orders, Gaussian tail; rs_headexact.py) reproduces the measured head curves within 0.005,
so the excess is the truncation of the lattice sum (a² = bc is included, −1 to −2%); it gives the negative weight of the smallest relations, the cut
near K/7–K/5 and the more negative small relations at larger α that the head experiment found; single relations at
K = 199: 10·21 = 14·15 κ ≈ 0.66–0.71 (amplified measurement extrapolated to fourth order ≈ 0.7), the two larger
relations rising with α as measured. Left over: the factor ≈ 1.4 in the total and the opposite α-trend of the total
(saturation when all relations align at once, sixth-order relations abc = def, the non-Gaussian correction, C0).
Count against energy (rs_maier.md §24.3, K = 126, subtorus over T^K): 58–96% of the logarithm of the energy offset is
the offset of the number of zeros counted in the band (abs(Im ρ) < 2/L), smoothly in α = 1 … 3; the per-zero part
peaks just above the Gram frequency (×1.15 at α = 1.06) and fades by α = 2.5. Plan for the formula: first the
fourth-order response of the expected count E N(L) = E Σ_ρ w(L Im ρ) (one-point Kac–Rice for complex zeros near the
line, no phases), which should carry most of 𝒦; then the L-dependent remainder near α ≈ 1.
Outcome (rs_maier.md §23.2): wrong. The measured single-relation responses are smooth in α and mostly positive,
with no peaks at α ≈ k ± ω/θ′; the largest relation is weak for α ≤ 1.5 and stronger from α = 2, the smallest is
strongest at α = 1. The amplified measurement is not yet in the fourth-order regime (κ falls with ε), so the next
measurement uses common backgrounds across ε. A formula for R₄ must produce this smooth, mostly positive shape.
Mixed relations (pasted note): with head numbers (c, d) and tail numbers m, m′ (cm = dm′), there are about K/max(c, d)
of them per head pair; unsuppressed, their squares would sum to ≈ 1/n₀ and force n₀ to grow like K/log²K; with
the cut they only count for m ≳ K/7, squares O(1/K), and a fixed n₀ suffices. At K = 399 and 599 the whole tail part
of the C-sum, mixed relations included, is ≤ 0.003. [Round 68: they are unsuppressed; they carry 93–97% of T, the
bare weight is W(n₀) ≈ 1.2 log n₀/n₀, and the ≤ 0.003 at K ≤ 599 is the predicted 2·10⁻⁵, which grows like K/H⁴.]
Higher orders (abs(k)₁ > 4): analytic continuation in a few coordinates and Cauchy estimates; merged pairs are
smooth (Lemma C of step 1).
Measured inputs: order abs(j)² ≈ 6–8 (§18.3, K = 69 … 399); spread nearly a function of M/K (§18.4); the gradient
part of the exact relations is small (C-sum between points of one coset 0.009 ± 0.009 at K = 399, §20.1).

## Lemma 2.4 — the tilts [Argument; for Lemma 2.0's fixed head]

Per piece the tilt is λ* times a piece energy, λ* m ≈ 2/(270 α²) ≈ 0.0074/α²; with the head fixed and the pieces
nearly independent (= C4 of step1_lemma.md), each pair estimate of 2.2–2.3 changes by a relative O(λ* m) under
the tilt. The quantitative independence is the same analysis as 2.3 and is written with it.

## Lemma 2.4* — the tilts in Lemma 2.0* [Proved as a reduction, Round 73; input (A*_c) open]

Notation of Lemma 2.0*. The M-cosets c + M partition T^K, and μ = ∫ μ_c dc with μ_c the Haar measure of c + M and dc
that of T^K/M. For λ ≥ 0: μ_λ ∝ e^{λΨ} μ (the tilt of (A*)), μ_{λ,c} ∝ e^{λΨ} μ_c (the tilt inside one coset),
Z_c(λ) = ∫ e^{λΨ} dμ_c.

**Lemma 2.4*.** μ_λ = ∫ μ_{λ,c} ν_λ(dc) with ν_λ(dc) = Z_c(λ) dc / ∫ Z_c′(λ) dc′. So if for every coset c and every
0 ≤ λ < 2/b
(A*_c) E_{μ_{λ,c}} abs(∇Ψ)² ≤ b E_{μ_{λ,c}} Ψ,
then (A*) holds with the same b, whatever ν_λ is.
Proof. Disintegrate e^{λΨ} μ along the cosets, then integrate both sides of (A*_c) against ν_λ. ∎
Remarks. (i) This is the new argument for the tilts that the user's review asked for. The coset reweighting of
(vi′) (exponential in K, towards the cosets with the largest Var(R | c)) needs no estimate once (A*_c) holds with one
b for every coset. The pinning analysis of (vi‴) is needed only if (A*_c) fails on some cosets, to show that the tilt
does not reach them.
(ii) What (A*_c) asks. ∇Ψ = 1{Ψ > 0}(I − P_Λ)∇Φ̃ is the full phase gradient on T^K, all K directions including those
that leave the coset, taken at the points of c + M. The pieces of a configuration on c + M are samples of one
function along the Kronecker flow u ↦ ψ(u) inside the coset (Lemma 2.1, ψ(u) ∈ M). So (A*_c) splits as before:
- the within-piece part (step 1, per piece). On the coset c it is about b₁P(c), while 2.0*'s Ψ has mean S′ on every
  coset, so for 2.0* (A*_c) needs P(c)(1 + C_c) ≲ (b/b₁)S′ (remark (vii) of 2.0*); the ratio form of Lemma 2.0**
  needs a lower bound on P(c) instead;
- the cross-piece part in that coset, i.e. the spectral measure Σ_χ F_K(ω_χ) abs(Σ_{k∈χ} k X̂_k e^{ik·c})² over χ ∉ Λ,
  whose density near ω = 0 is the per-coset near-atom density of (vi′);
- the tilt inside the coset, piece by piece as in Lemma 2.4 (relative O(λ*m) per piece), given the near-independence
  along the flow that the same density expresses.
(iii) Measured (rs_maier.md §32.33 end), phase derivative only (see (v″)): the untilted per-coset C-sum, atom-free
part (intercept against stretch length), is −0.06 … +0.02 ± 0.02 at K = 10⁴ and 10⁵ on generic cosets (T^K), on the
cosets with the defects among n ≤ 16 or n ≤ 128 at 0, and on M, where every orbit is coherent. The slope (the exact
atoms, ∇P(c)) appears only on generic cosets. Structured cosets and K = 10⁶ are being measured.
(iv) Step 1 per coset (Round 73; exploratory, rs_maier.md §32.33 end). Step 1's b₁ is established for uniform phases
on T^K (step1_lemma.md B1, C1, C2; on the subtorus they do not apply). Measured at the window, the within-piece phase
gradient per unit energy, relative to T^K, is:
- ×1.2 when the phases of n ≤ 16 are multiplicative;
- ×1.6–1.7 for n ≤ 128, not growing from K = 10⁴ to 10⁵;
- ×1.2–2.9 on the structured cosets, lowest with a_2 turned by π and highest with the defects of v₂ = 2 at π;
- ×3.2 → ×4.6 on M from K = 10⁴ to 10⁵.
The excess sits in the head (n ≤ 128) and is phase, not modulus. So (A*_c) needs step 1 on the cosets the tilt
reaches, and there its constant grows with the multiplicative range. If the pinned range grows like K/H² ((vi‴)), b
could pick up a slowly growing factor, which the target C N log²N cannot absorb. Measured at K = 10⁴ (the n₁ scan):
relative to T^K the ratio is 0.43 + 0.275 ln n₁ for n₁ = 16 … 2048 (χ² p 0.59), and M's 3.28 lies above even that
line. So the step-1 constant grows like log of the multiplicative range, and b stays bounded only if the tilt's
multiplicative reach does. Turning a_6 by π lowers the window variance by a quarter (test V), enough for the tilt to
pin the relations of 6 from K ≈ 10⁶ on. How far the tilt reaches, measured (tests A and B, rs_maier.md §32.33 end):
turning one coefficient a_n of M by π lowers the window variance by δ(n) ≈ 0.85 n^{−0.48 ± 0.12} for n = 2 … 10 at
K = 10⁴ — the coefficient's own size n^{−1/2} — and by less than the noise (± 0.1 … 0.2) from n = 30. At fixed n₁ the
ratio does not grow with K (n₁ = 2048: 2.52, 2.56, 2.39 at K = 10⁴, 3·10⁴, 10⁵); at fixed n₁/K it grows like ln n₁
(0.315 per e-fold of K); M grows 0.56 per e-fold (a log or K^{0.14}, undecided). Solving a(K) m̄ δ(n₁) = 1 with
a(K) = s₀K/r(n₁)² gives n₁ ≈ 10 … 50 at K = 10⁶, 10³ … 10⁵ at 10⁸, and 4·10⁸ up to K at 10¹². So if δ keeps falling
like n^{−1/2}, b grows like ln K and the bridge loses one log (N log³N, known under RH). Open: δ(n) for n ~ 10³ … 10⁵
at about 0.01, measured or derived (its proportionality to |a_n| suggests computing it as a covariance).
Where step 1's excess comes from (test Z): isolated zeros with small |F′| (λ = |F′|/median between 1/16 and 1/2)
carry 76–80% of r_M − 1, pairs within one bin 21–25%, pairs split by a bin edge nothing. PE is a smooth symmetric
function of the zeros, so a colliding pair's ±1/(2√ε) cancels in its gradient and could enter only through the
C-sum's hard bins. The growth with K comes from the far tail of ln λ, which widens from zero to zero (Var ln λ on M
0.80 → 0.88 from K = 10⁴ to 10⁵, the per-window level flat): the Selberg-type spread of log|f|. Ceding the
lowest-level windows within Lemma 7's budget O(1/log t) leaves the growth unchanged. In the ratio form (2.0**) b on
coset c is b₁(c)P(0)/P(c), and P(M)/P(0) stays at 1.44, so b on M still grows. Hence b grows like ln K on M-like
cosets in either form, and the target needs the tilt to stay away from them. It does not (test RT): in 2.0* the tilt
weighs Var(R | c) ≈ v P(c)² with v nearly the same on every coset measured, so it follows the coset mean, which falls
from M like 1 − m² ≈ 1.9 n^{−0.96} per coefficient turned (test A's absolute drops are mostly this). The self-consistent
pinned range is then about K/log²K (13–22, 440–800, 1.4–2.7·10⁶ at K = 10⁶, 10⁸, 10¹²) and b ≈ r(n₁) grows about
0.24 per e-fold of K. With 2.0**'s failure ((vi) there), both forms lose one log: the bridge as designed gives
N log³N, which RH already gives. (The tilt is used here in its small-λ, variance form.)
(v) Uniformity in c is a sup over cosets, but of the atom-free cross-piece part, not of the coset mean (the sup of
route (ii), which T7 failed). The ℓ¹ bound over each orbit is reached only where every orbit's phases line up with its
coefficients; M lines up all the phases, and there the atom-free part is about 0.

## Combination

For Lemma 2.0 (fixed head): 2.0–2.4 give the inequality of §0 for the tail gradient; with step 1 this is the
self-bounding inequality with a K-independent b, and Herbst plus the volume lemma (step 3) then bound Φ̃ at every point
with χ > 0, ζ included.
For Lemma 2.0*: (A*) from Lemma 2.4* and (A*_c) for every coset (step 1 per piece; Lemma 2.2 per coset, with the exact
atoms removed by P_Λ; the tilt inside the coset); (C*) from step 3 on the weighted set; the means E_μΦ̃ and P(0); and
the local wall sup_E P (remarks (iv), (iv′) of 2.0*). Then Φ̃(ζ) ≤ 4 sup_E P + 3 E_μΦ̃ + 6bV.

## Where numerics may still be needed

- The kernel 𝒦 of Lemma 2.3: does it vanish above ω ≈ 2 and reproduce the cut positions 8, 16, 32? [Answered,
  Round 68: it reproduces the signed cut but does not vanish; it is largest for the smallest numbers.]
- Conditional means of the count over heads or over tail cosets (the sup that routes (i) and (ii) of Lemma 2.3 need):
  rs_headexact.py computes them at all orders with a Gaussian tail; the energy needs a two-point version.
  [Round 72: the count, and the diagonal D, are capped for every configuration (count cap above), so only O needs a
  sup. A head-exact two-point version for O would see only the head-internal relations; O's coset excess needs a
  multiplicative range ∝ K (rs_maier.md §30.6), so it could serve input (B), not route (ii). The Gaussian-tail step
  itself checks to 0.003 at K = 126.]
- The sup over cosets of the coset energy at non-Bragg L: so far only the defect cosets of §27 and random twists were
  measured (all below the subtorus); a search over twists (climbing in the coset coordinate) is the direct test.
  [Rounds 70–71: climbs from the subtorus and from random twists, 12 random directions, and the structured Euler-factor
  twists (η, p = 2 φ = π/2, p = 3 φ = 2π/3 and π, p = 5) all end at or below the subtorus, rs_maier.md §28.3–28.4,
  §29.2. Local evidence only; the first-order coefficient table does not give a K-independent global bound, §29.3.]
  [Round 72: with the Bragg band of conditional_theorem.md §11 the chain uses the energy only from K ≈ 1050 on. At
  K = 1500 in that stretch: the subtorus' O excess +0.038 … +0.021 n₀, flat from K = 126; tail defects n = 17 … 100
  and a₁ flipped below the subtorus in PE and O. Tail defects have first harmonics at c ≈ 0.45 with heights ∝ n^{−0.8},
  second harmonics invisible (≤ 0.006); open whether the heights grow with K (about ×1.7 from K = 126 to 399 for
  n = 17, 32), which would push the band's lower edge below log 16.]
- How the NA_loc smoothing in L enters near the Bragg windows (rs_local_global.md §1). [Round 70: only through the
  tail of e^{−2abs(τ)}; a compactly supported kernel removes it, rs_maier.md §28.1.]
- The non-exact part of the C-sum (≈ 0.05 at K = 199 … 599 on independent phases, not growing): where it lives in n
  (§21), and whether Lemma 2.2 or 2.3 must absorb it. [Round 63: in n ≤ 16, mostly n = 1 at α = 1.06. Round 71, at
  the chain's probes through the kernel k (rs_maier.md §29.5): the n = 1 part was the edge of the Gram spike; what
  is left, ≈ +0.025 ± 0.009, sits in the head and goes to Lemma 2.0; n > 16 is zero within ± 0.003. Open: its
  K-dependence at fixed L − 2θ′ (a K = 599 run).]
