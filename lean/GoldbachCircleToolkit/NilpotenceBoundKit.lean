/-
Extract finite fiber dimension tests over a Noetherian base and a uniform exponent from finite truncations.
Main results include NilpotenceBound.exists_presentation_matrix, NilpotenceBound.exists_fiber_bound, NilpotenceBound.finite_fiber_tests, NilpotenceBound.finite_truncation, NilpotenceBound.pow_eq_zero_of_fiber, NilpotenceBound.exists_uniform_exponent.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Uniform nilpotence from finite-dimensional fibers

The first part produces finitely many dimension tests for a family of finite
modules over a Noetherian ring. The second applies them to powers of algebra
generators. The bound applies to every field specialization that passes
one truncation test. Its value is not computed here.
-/

namespace GoldbachCircleToolkit.NilpotenceBound

open scoped TensorProduct

section Fibers

/-- The matrix comes from a presentation over the base ring and works over
every field receiving a map from that ring. -/
theorem exists_presentation_matrix (R M : Type) [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ n m : ℕ, ∃ P : Matrix (Fin n) (Fin m) R,
      ∀ (k : Type) [Field k] [Algebra R k],
        Module.finrank k (k ⊗[R] M) + (P.map (algebraMap R k)).rank = n := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R M
  obtain ⟨m, s, hs⟩ := Module.Finite.exists_fin' R (LinearMap.ker g)
  let f := (LinearMap.ker g).subtype.comp s
  have hfg : Function.Exact f g := by
    rw [LinearMap.exact_iff, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hs),
      Submodule.range_subtype]
  let b := Pi.basisFun R (Fin n)
  let c := Pi.basisFun R (Fin m)
  refine ⟨n, m, LinearMap.toMatrix c b f, ?_⟩
  intro k _ _
  have hk : Function.Exact (f.baseChange k) (g.baseChange k) := lTensor_exact k hfg hg
  let d := Algebra.TensorProduct.basis k b
  have : Module.Finite k (k ⊗[R] (Fin n → R)) := Module.Finite.of_basis d
  rw [← LinearMap.toMatrix_baseChange,
    Matrix.rank_eq_finrank_range_toLin _ d (Algebra.TensorProduct.basis k c),
    Matrix.toLin_toMatrix, ← hk.linearMap_ker_eq]
  have h := (g.baseChange k).finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr (g.baseChange_surjective k hg), finrank_top,
    Module.finrank_eq_card_basis d, Fintype.card_fin] at h

private theorem full_minor {k : Type} [Field k] {m n : ℕ} (P : Matrix (Fin n) (Fin m) k) :
    ∃ (r : Fin P.rank → Fin n) (c : Fin P.rank → Fin m), (P.submatrix r c).det ≠ 0 := by
  have hc := Submodule.exists_fun_fin_finrank_span_eq k (Set.range P.col)
  rw [← P.rank_eq_finrank_span_cols] at hc
  obtain ⟨v, hv, he, _⟩ := hc
  choose c hc using hv
  let Q := P.submatrix id c
  have hQ : Q.col = v := funext hc
  have hr := Submodule.exists_fun_fin_finrank_span_eq k (Set.range Q.row)
  have hd : Module.finrank k (Submodule.span k (Set.range Q.row)) = P.rank := by
    rw [← Q.rank_eq_finrank_span_row, Q.rank_eq_finrank_span_cols, hQ, he,
      ← P.rank_eq_finrank_span_cols]
  rw [hd] at hr
  obtain ⟨w, hw, _, hli⟩ := hr
  choose r hr using hw
  have hi : LinearIndependent k (P.submatrix r c).row := by
    rw [show (P.submatrix r c).row = w from funext hr]
    exact hli
  exact ⟨r, c, ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hi)).ne_zero⟩

/-- A principal open neighborhood on which the dimension of the fiber
cannot increase. The witness is a minor of a presentation matrix. -/
theorem exists_fiber_bound (R M : Type) [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (k : Type) [Field k] [Algebra R k] :
    ∃ r : R, algebraMap R k r ≠ 0 ∧ ∀ (L : Type) [Field L] [Algebra R L],
      algebraMap R L r ≠ 0 → Module.finrank L (L ⊗[R] M) ≤ Module.finrank k (k ⊗[R] M) := by
  obtain ⟨n, m, P, hd⟩ := exists_presentation_matrix R M
  obtain ⟨rows, cols, hdet⟩ := full_minor (P.map (algebraMap R k))
  have h (L : Type) [Field L] [Algebra R L] :
      algebraMap R L (P.submatrix rows cols).det =
        ((P.map (algebraMap R L)).submatrix rows cols).det := by
    rw [RingHom.map_det]
    rfl
  refine ⟨(P.submatrix rows cols).det, by rw [h]; exact hdet, ?_⟩
  intro L _ _ hr
  rw [h] at hr
  have hle := Matrix.rank_submatrix_le (P.map (algebraMap R L)) rows cols
  rw [Matrix.rank_of_det_ne_zero hr, Fintype.card_fin] at hle
  have hk := hd k
  have hL := hd L
  omega

/-- Finitely many tests suffice for a possibly infinite family of modules.
The dimension threshold is allowed to depend on the module. -/
theorem finite_fiber_tests (R : Type) [CommRing R] [IsNoetherianRing R] {ι : Type*}
    (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Finite R (M i)] (b : ι → ℕ) :
    ∃ s : Finset ι, ∀ (k : Type) [Field k] [Algebra R k],
      (∃ i, Module.finrank k (k ⊗[R] M i) < b i) →
        ∃ i ∈ s, Module.finrank k (k ⊗[R] M i) < b i := by
  classical
  let good (r : R) (i : ι) := ∀ (k : Type) [Field k] [Algebra R k],
    algebraMap R k r ≠ 0 → Module.finrank k (k ⊗[R] M i) < b i
  let S := {r : R | ∃ i, good r i}
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp
    (IsNoetherian.noetherian (Submodule.span R S))
  have h (r : s) : ∃ i, good r i := hs r.property
  choose pick hp using h
  refine ⟨Finset.univ.image pick, ?_⟩
  rintro k _ _ ⟨i, hi⟩
  obtain ⟨r, hr, hbound⟩ := exists_fiber_bound R (M i) k
  have hrS : r ∈ S := ⟨i, fun L _ _ hx => (hbound L hx).trans_lt hi⟩
  by_contra hbad
  have hker : Submodule.span R S ≤ RingHom.ker (algebraMap R k) := by
    rw [he, Submodule.span_le]
    intro x hx
    let y : s := ⟨x, hx⟩
    apply RingHom.mem_ker.mpr
    by_contra hn
    exact hbad ⟨pick y, Finset.mem_image_of_mem pick (Finset.mem_univ y), hp y k hn⟩
  exact hr (hker (Submodule.subset_span hrS))

end Fibers

section Nilpotence

variable {A : Type*} [CommRing A] {ι : Type*}

/-- Truncate each component separately. This ideal need not equal the
corresponding power of the ideal spanned by the family. -/
def powerIdeal (x : ι → A) (d : ℕ) : Ideal A :=
  Ideal.span (Set.range fun i => x i ^ d)

/-- Componentwise truncation makes a finitely generated algebra module-finite. -/
theorem finite_truncation (R : Type) [CommRing R] [Algebra R A] [Finite ι]
    (x : ι → A) (hx : Algebra.adjoin R (Set.range x) = ⊤) (d : ℕ) :
    Module.Finite R (A ⧸ powerIdeal x d) := by
  let q := Ideal.Quotient.mkₐ R (powerIdeal x d)
  have htop : Algebra.adjoin R (q '' Set.range x) = ⊤ := by
    rw [Algebra.adjoin_image, hx, Algebra.map_top]
    exact (AlgHom.range_eq_top q).mpr (Ideal.Quotient.mkₐ_surjective R _)
  have hint : ∀ y ∈ q '' Set.range x, IsIntegral R y := by
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have hz : q (x i) ^ d = 0 := by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
    apply IsIntegral.of_pow (Nat.succ_pos d)
    rw [pow_succ, hz, zero_mul]
    exact isIntegral_zero
  have hfin := Algebra.finite_adjoin_of_finite_of_isIntegral ((Set.finite_range x).image q) hint
  rw [htop] at hfin
  exact Module.Finite.equiv (Subalgebra.topEquiv (R := R) (A := A ⧸ powerIdeal x d)).toLinearEquiv

private theorem lower_power {k B : Type} [Field k] [CommRing B] [Algebra k B]
    [Module.Finite k B] {b : B} {d : ℕ} (hb : b ^ d = 0) (hd : Module.finrank k B < d) :
    b ^ (d - 1) = 0 := by
  let T := Algebra.lmul k B b
  have hker (n : ℕ) : (1 : B) ∈ LinearMap.ker (T ^ n) ↔ b ^ n = 0 := by
    unfold T
    rw [LinearMap.mem_ker, ← map_pow, Algebra.coe_lmul_eq_mul]
    change b ^ n * 1 = 0 ↔ _
    rw [mul_one]
  apply (hker _).mp
  rw [Module.End.ker_pow_eq_ker_pow_finrank_of_le (show Module.finrank k B ≤ d - 1 by omega),
    ← Module.End.ker_pow_eq_ker_pow_finrank_of_le hd.le]
  exact (hker d).mpr hb

/-- If dropping the exponent introduces no new generators, the lower powers
already vanish for families in the Jacobson radical. -/
theorem pow_eq_zero_of_stable [Finite ι] {x : ι → A}
    (hx : ∀ i, x i ∈ Ring.jacobson A) {n : ℕ}
    (h : powerIdeal x n ≤ powerIdeal x (n + 1)) (i : ι) : x i ^ n = 0 := by
  have hzero : powerIdeal x n = ⊥ := by
    apply Submodule.eq_bot_of_le_smul_of_le_jacobson (Ring.jacobson A) (powerIdeal x n)
      (Submodule.fg_span (Set.finite_range _)) _ le_rfl
    apply h.trans
    change powerIdeal x (n + 1) ≤ Ring.jacobson A * powerIdeal x n
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change x j ^ (n + 1) ∈ Ring.jacobson A * powerIdeal x n
    rw [pow_succ']
    exact Ideal.mul_mem_mul (hx j) (Ideal.subset_span ⟨j, rfl⟩)
  exact Ideal.mem_bot.mp (hzero ▸ (show x i ^ n ∈ powerIdeal x n from
    Ideal.subset_span ⟨i, rfl⟩))

variable {A : Type} [CommRing A] [Finite ι]

/-- A small fiber at exponent `d` forces vanishing already at exponent `d - 1`.
The target can be any algebra over the field with compatible scalar action. -/
theorem pow_eq_zero_of_fiber {R k : Type} [CommRing R] [Algebra R A] [Field k]
    [Algebra R k] {x : ι → A} {d : ℕ}
    [Module.Finite R (A ⧸ powerIdeal x d)]
    (hd : Module.finrank k (k ⊗[R] (A ⧸ powerIdeal x d)) < d)
    {B : Type*} [CommRing B] [Algebra R B] [Algebra k B] [IsScalarTower R k B]
    (f : A →ₐ[R] B) (hf : ∀ i, f (x i) ∈ Ring.jacobson B) (i : ι) :
    f (x i) ^ (d - 1) = 0 := by
  let I := powerIdeal x d
  let J := powerIdeal (f ∘ x) d
  let q := Ideal.Quotient.mkₐ R J
  let p := Ideal.Quotient.mkₐ R I
  let t : A ⧸ I →ₐ[R] k ⊗[R] (A ⧸ I) := Algebra.TensorProduct.includeRight
  have hker : I ≤ RingHom.ker (q.comp f).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change q (f (x j ^ d)) = 0
    rw [map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
  let g := Ideal.Quotient.liftₐ I (q.comp f) (fun a ha => hker ha)
  let m := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom R k (B ⧸ J)) g
  have he (a : A) : m (t (p a)) = q (f a) := by
    change m (1 ⊗ₜ[R] p a) = _
    rw [Algebra.TensorProduct.productMap_right_apply]
    rfl
  apply pow_eq_zero_of_stable (x := f ∘ x) hf _ i
  rw [Nat.sub_add_cancel (Nat.zero_lt_of_lt hd)]
  apply Ideal.span_le.mpr
  rintro _ ⟨j, rfl⟩
  have hnil : t (p (x j)) ^ d = 0 := by
    rw [← map_pow, ← map_pow]
    exact (congrArg t (show p (x j ^ d) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩))).trans (map_zero t)
  have hdrop := congrArg m (lower_power hnil hd)
  rw [map_pow, he, map_zero, ← map_pow] at hdrop
  exact Ideal.Quotient.eq_zero_iff_mem.mp hdrop

/-- A common exponent for all fibers admitting a small truncation.
No uniform choice of the witnessing truncation is assumed. -/
theorem exists_uniform_exponent (R : Type) [CommRing R] [IsNoetherianRing R]
    [Algebra R A] (x : ι → A) (hx : Algebra.adjoin R (Set.range x) = ⊤) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] [Algebra R k],
      (∃ d, Module.finrank k (k ⊗[R] (A ⧸ powerIdeal x d)) < d) →
      ∀ (B : Type*) [CommRing B] [Algebra R B] [Algebra k B] [IsScalarTower R k B]
        (f : A →ₐ[R] B), (∀ i, f (x i) ∈ Ring.jacobson B) → ∀ i, f (x i) ^ N = 0 := by
  let : ∀ d, Module.Finite R (A ⧸ powerIdeal x d) := finite_truncation R x hx
  obtain ⟨s, hs⟩ := finite_fiber_tests R (fun d => A ⧸ powerIdeal x d) id
  refine ⟨s.sup (fun d => d - 1), ?_⟩
  intro k _ _ hd B _ _ _ _ f hf i
  obtain ⟨d, hds, hsmall⟩ := hs k hd
  exact pow_eq_zero_of_le (Finset.le_sup (f := fun d => d - 1) hds)
    (pow_eq_zero_of_fiber hsmall f hf i)

end Nilpotence

end GoldbachCircleToolkit.NilpotenceBound
