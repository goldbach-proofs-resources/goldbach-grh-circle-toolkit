/-
Build nonzero invariant tensors from compatible pairings or a determinant-one action on an exterior square.
Main results include ExteriorInvariants.good_pair, ExteriorInvariants.good_volume, ExteriorInvariants.good_reindex, ExteriorInvariants.good_sigma, ExteriorInvariants.good_repeat.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
import Mathlib

namespace GoldbachCircleToolkit

section
namespace ExteriorInvariants

abbrev W (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def wedge {K : Type} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    Matrix (W n) (W n) K := Matrix.of fun i j =>
  A i.val.1 j.val.1 * A i.val.2 j.val.2 - A i.val.1 j.val.2 * A i.val.2 j.val.1

abbrev Pairs {C I : Type} (d : C → ℕ) (c : I → C) :=
  (i : I) → Fin (d (c i)) × Fin (d (c i))

def Good {K G C I : Type} [Field K] [Group G] [Fintype I] [DecidableEq I]
    (d : C → ℕ) (R : ∀ c, G →* Matrix (Fin (d c)) (Fin (d c)) K) (c : I → C) : Prop :=
  ∃ x : Pairs d c → K, x ≠ 0 ∧
    (∀ z : Pairs d c, ∀ i : I, x (Function.update z i (z i).swap) = -x z) ∧
    ∀ (g : G) (w : Pairs d c), (∑ z : Pairs d c, x z * ∏ i : I,
      (R (c i) g (w i).1 (z i).1 * R (c i) g (w i).2 (z i).2)) = x w

end ExteriorInvariants
end

section
namespace ExteriorInvariants

private def pairEquiv (n : ℕ) : ((W n ⊕ W n) ⊕ Fin n) ≃ Fin n × Fin n where
  toFun := Sum.elim (Sum.elim (fun p => p.val) (fun p => p.val.swap)) (fun i => (i, i))
  invFun p := if h : p.1 < p.2 then .inl (.inl ⟨p,h⟩)
    else if h' : p.2 < p.1 then .inl (.inr ⟨p.swap,h'⟩) else .inr p.1
  left_inv := by
    rintro ((p | p) | i)
    · simp [p.property]
    · simp [p.property, not_lt_of_ge p.property.le]
    · simp
  right_inv := by
    rintro ⟨i,j⟩
    rcases lt_trichotomy i j with h | h | h
    · simp [h]
    · subst j; simp
    · simp [h, not_lt_of_ge h.le]

theorem sum_pairs {M : Type} [AddCommMonoid M] {n : ℕ} (f : Fin n × Fin n → M) :
    (∑ p, f p) = (∑ p : W n, (f p.val + f p.val.swap)) + ∑ i, f (i,i) := by
  rw [← Equiv.sum_comp (pairEquiv n) f, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Finset.sum_add_distrib]
  rfl

theorem wedge_mul {K : Type} [Field K] {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) :
    wedge (A*B) = wedge A * wedge B := by
  ext i j
  let f := fun p : Fin n × Fin n =>
    A i.val.1 p.1 * B p.1 j.val.1 * (A i.val.2 p.2 * B p.2 j.val.2) -
    A i.val.1 p.1 * B p.1 j.val.2 * (A i.val.2 p.2 * B p.2 j.val.1)
  have hd : ∀ k, f (k,k) = 0 := by intro k; dsimp [f]; ring
  calc
    _ = ∑ p, f p := by
      simp only [wedge, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        f, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1 <;> rw [Finset.sum_comm]
    _ = _ := by
      rw [sum_pairs, Finset.sum_eq_zero (fun i _ => hd i), add_zero, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro p _
      simp only [wedge, Matrix.of_apply, f, Prod.fst_swap, Prod.snd_swap]
      ring

theorem wedge_one (K : Type) [Field K] (n : ℕ) :
    wedge (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  ext i j
  simp only [wedge, Matrix.of_apply, Matrix.one_apply]
  have hi := i.property
  have hj := j.property
  by_cases h : i = j
  · subst j
    simp [hi.ne, hi.ne']
  · have hne : i.val.1 ≠ j.val.1 ∨ i.val.2 ≠ j.val.2 := by
      by_contra! hh
      exact h (Subtype.ext (Prod.ext hh.1 hh.2))
    have hne' : i.val.1 ≠ j.val.2 ∨ i.val.2 ≠ j.val.1 := by omega
    rcases hne with h₁|h₁ <;> rcases hne' with h₂|h₂ <;> simp [h,h₁,h₂]

end ExteriorInvariants
end

section
namespace ExteriorInvariants

open Matrix in
theorem wedge_det {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (ha : A.det = 1) : (wedge A).det = 1 := by
  rcases subsingleton_or_nontrivial (Fin n) with h | h
  · let : IsEmpty (W n) := ⟨fun p => p.property.ne (Subsingleton.elim _ _)⟩
    exact det_isEmpty
  let φ : Matrix (Fin n) (Fin n) K →* K :=
    { toFun := fun M => (wedge M).det
      map_one' := by rw [wedge_one, det_one]
      map_mul' := fun M N => by rw [wedge_mul, det_mul] }
  have hφ (M : Matrix (Fin n) (Fin n) K) (hM : M.det ≠ 0) : φ M ≠ 0 :=
    (((isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM)).map φ).ne_zero
  let D (i : Fin n) (c : K) := diagonal (fun k => if k = i then c else 1)
  have hD (i : Fin n) (c : K) (hc : c ≠ 0) : φ (D i c) ≠ 0 :=
    hφ _ (by simp [D, hc])
  refine SpecialLinearGroup.diagonal_transvection_induction'
    (fun M => φ M.val = 1) ⟨A,ha⟩ ?_ ?_ ?_
  · intro i j hij c hc
    let S := (Equiv.swap i j).permMatrix K
    have hS : φ S ≠ 0 := hφ _ (by simp [S, Equiv.Perm.sign_swap hij])
    have hcomm : S * D i c = D j c * S := by
      ext a b
      simp only [D, diagonal_mul, mul_diagonal, S, Equiv.Perm.permMatrix,
        PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
      simp only [Equiv.swap_apply_def]
      split_ifs <;> simp <;> grind
    have he : φ (D i c) = φ (D j c) := by
      apply mul_left_cancel₀ hS
      rw [← map_mul, hcomm, map_mul, mul_comm]
    have hd : (SpecialLinearGroup.diag2n hij c hc).val * D j c = D i c := by
      rw [SpecialLinearGroup.diag2n_coe]
      unfold D
      rw [diagonal_mul_diagonal]
      congr 1
      funext a
      by_cases hi : a = i
      · simp [hi, hij]
      · by_cases hj : a = j <;> simp [hi, hj, hij.symm, inv_mul_cancel₀ hc]
    apply mul_right_cancel₀ (hD j c hc)
    rw [← map_mul, hd, he, one_mul]
  · intro i j hij c
    let T := Matrix.transvection i j c
    have ht : φ T ≠ 0 := hφ _ (by simp [T, hij])
    have he : D i 2 * T = (T*T) * D i 2 := by
      unfold T
      rw [transvection_mul_transvection_same i j hij]
      simp only [Matrix.transvection, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
        Matrix.one_mul]
      congr 1
      ext a b
      simp only [D, diagonal_mul, mul_diagonal, single, of_apply]
      by_cases hab : i = a ∧ j = b
      · obtain ⟨rfl,rfl⟩ := hab
        simp [hij.symm, two_mul]
      · simp [hab]
    change φ T = 1
    have hh := congrArg φ he
    simp only [map_mul] at hh
    apply mul_left_cancel₀ ht
    rw [mul_one]
    apply mul_right_cancel₀ (hD i 2 (by norm_num))
    rw [← hh, mul_comm]
  · intro M N hM hN
    change φ (M.val * N.val) = 1
    rw [map_mul, hM, hN, one_mul]

end ExteriorInvariants
end

section
namespace ExteriorInvariants

theorem card_w (n : ℕ) : Fintype.card (W n) = Nat.choose n 2 := by
  unfold W
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]

theorem orbits {I : Type} [Fintype I] (σ : Equiv.Perm I)
    (hi : ∀ i, σ (σ i) = i) (hn : ∀ i, σ i ≠ i) :
    ∃ (S : Finset I) (e : (Σ _ : ↥S, Bool) ≃ I),
      ∀ a : ↥S, e ⟨a,false⟩ = a.val ∧ e ⟨a,true⟩ = σ a.val := by
  classical
  let φ := Fintype.equivFin I
  let S := Finset.univ.filter (fun i => φ i < φ (σ i))
  have mem (i : I) : i ∈ S ↔ φ i < φ (σ i) := by simp [S]
  have sep (a b : ↥S) : a.val ≠ σ b.val := by
    intro he
    have ha := (mem a.val).mp a.property
    rw [he, hi] at ha
    exact (lt_asymm ha) ((mem b.val).mp b.property)
  let f : (Σ _ : ↥S, Bool) → I := fun p => if p.2 then σ p.1.val else p.1.val
  have inj : Function.Injective f := by
    rintro ⟨a, _ | _⟩ ⟨b, _ | _⟩ h
    · have hab : a = b := Subtype.ext h
      rw [hab]
    · exact (sep a b h).elim
    · exact (sep b a h.symm).elim
    · have hab : a = b := Subtype.ext (σ.injective h)
      rw [hab]
  have surj : Function.Surjective f := by
    intro i
    rcases lt_or_gt_of_ne (φ.injective.ne (hn i)) with h | h
    · have hs : σ i ∈ S := (mem _).mpr (by rw [hi]; exact h)
      exact ⟨⟨⟨σ i, hs⟩, true⟩, hi i⟩
    · exact ⟨⟨⟨i, (mem i).mpr h⟩, false⟩, rfl⟩
  exact ⟨S, Equiv.ofBijective f ⟨inj, surj⟩, fun _ => ⟨rfl, rfl⟩⟩

end ExteriorInvariants
end

section
namespace ExteriorInvariants
open Finset

variable {K α β : Type} [Field K]

private def alt2 (Q : Matrix α β K) (i : α × α) (j : β × β) : K :=
  Q i.1 j.1 * Q i.2 j.2 - Q i.2 j.1 * Q i.1 j.2

private theorem alt2_transpose (Q : Matrix α β K) (i : α × α) (j : β × β) :
    alt2 Q.transpose j i = alt2 Q i j := by
  simp only [alt2, Matrix.transpose_apply]
  ring

private theorem alt2_sum [Fintype β] (Q : Matrix α β K) (i : α × α) (x y : β → K) :
    (∑ j : β × β, alt2 Q i j * (x j.1 * y j.2)) =
      Q.mulVec x i.1 * Q.mulVec y i.2 - Q.mulVec x i.2 * Q.mulVec y i.1 := by
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mulVec,dotProduct,Finset.sum_mul_sum,← Finset.sum_sub_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  unfold alt2
  ring

private theorem alt2_right [Fintype β] (Q : Matrix α β K) (B : Matrix β β K)
    (i : α × α) (j : β × β) :
    (∑ t : β × β, alt2 Q i t * (B j.1 t.1 * B j.2 t.2)) =
      alt2 (Q * B.transpose) i j := by
  rw [alt2_sum Q i (B j.1) (B j.2)]
  simp only [alt2,Matrix.mulVec,dotProduct,Matrix.mul_apply,Matrix.transpose_apply]

private theorem alt2_action [Fintype α] [Fintype β] (Q : Matrix α β K)
    (A : Matrix α α K) (B : Matrix β β K) (i : α × α) (j : β × β) :
    (∑ s : α × α, ∑ t : β × β, alt2 Q s t *
      ((B j.1 t.1 * B j.2 t.2) * (A i.1 s.1 * A i.2 s.2))) =
        alt2 (A * Q * B.transpose) i j := by
  calc
    _ = ∑ s : α × α, alt2 (Q * B.transpose) s j * (A i.1 s.1 * A i.2 s.2) := by
      refine sum_congr rfl fun s _ => ?_
      rw [← alt2_right Q B s j, sum_mul]
      exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    _ = _ := by
      simp_rw [← alt2_transpose (Q * B.transpose) _ j]
      rw [alt2_right, ← Matrix.transpose_mul A (Q * B.transpose),alt2_transpose,
        Matrix.mul_assoc]

private theorem alt2_nonzero {n : ℕ} [Fintype β] (Q : Matrix (Fin n) β K)
    (ha : 2 ≤ n) (hq : Function.Surjective Q.mulVec) :
    ∃ i j, alt2 Q i j ≠ 0 := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := by intro e; have := congrArg Fin.val e; simp [i,j] at this
  obtain ⟨x,hx⟩ := hq (Pi.single i 1)
  obtain ⟨y,hy⟩ := hq (Pi.single j 1)
  by_contra! he
  have h := alt2_sum Q (i,j) x y
  simp [he,hx,hy,hij,hij.symm] at h

private def splitBool (f : Bool → Type) : ((i : Bool) → f i) ≃ (f false × f true) where
  toFun z := (z false,z true)
  invFun p := Bool.rec (motive := f) p.1 p.2
  left_inv z := by funext b; cases b <;> rfl
  right_inv _ := rfl

theorem good_pair {K G C : Type} [Field K] [CharZero K] [Group G]
    (d : C → ℕ) (R : ∀ c, G →* Matrix (Fin (d c)) (Fin (d c)) K)
    (a b : C) (ha : 2 ≤ d a) (Q : Matrix (Fin (d a)) (Fin (d b)) K)
    (hq : Function.Bijective Q.mulVec)
    (hg : ∀ g, R a g * Q * (R b g).transpose = Q) :
    Good d R (fun t : Bool => if t then b else a) := by
  let c := fun t : Bool => if t then b else a
  let E := splitBool (fun t => Fin (d (c t)) × Fin (d (c t)))
  let x := fun z : Pairs d c => alt2 Q (z false) (z true)
  refine ⟨x,?_,?_,?_⟩
  · obtain ⟨i,j,hij⟩ := alt2_nonzero Q ha hq.2
    intro hz
    exact hij (congrFun hz (E.symm (i,j)))
  · intro z t
    cases t <;> simp [x,alt2]
    ring
  · intro g w
    rw [← E.symm.sum_comp,Fintype.sum_prod_type]
    simp only [Fintype.prod_bool]
    have h := alt2_action Q (R a g) (R b g) (w false) (w true)
    rw [hg g] at h
    exact h

end ExteriorInvariants
end

section
namespace ExteriorInvariants

theorem good_reindex {K G C I J : Type} [Field K] [Group G]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (d : C → ℕ) (R : ∀ c, G →* Matrix (Fin (d c)) (Fin (d c)) K)
    (c : J → C) (e : I ≃ J) (h : Good d R (fun i => c (e i))) : Good d R c := by
  obtain ⟨x,hx,halt,hfix⟩ := h
  let E : Pairs d c ≃ Pairs d (fun i => c (e i)) :=
    (Equiv.piCongrLeft (fun j => Fin (d (c j)) × Fin (d (c j))) e).symm
  refine ⟨fun z => x (E z),?_,?_,?_⟩
  · intro h0
    apply hx
    funext y
    obtain ⟨z,rfl⟩ := E.surjective y
    exact congrFun h0 z
  · intro z j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [← halt (E z) i]
    apply congrArg x
    funext a
    by_cases hai : a = i
    · subst a
      change Function.update z (e i) (z (e i)).swap (e i) = _
      rw [Function.update_self,Function.update_self]
      rfl
    · change Function.update z (e i) (z (e i)).swap (e a) = _
      rw [Function.update_of_ne (e.injective.ne hai),Function.update_of_ne hai]
      rfl
  · intro g w
    refine Eq.trans ?_ (hfix g (E w))
    apply Fintype.sum_equiv E
    intro z
    dsimp only
    congr 1
    exact (e.prod_comp (fun j => R (c j) g (w j).1 (z j).1 *
      R (c j) g (w j).2 (z j).2)).symm

end ExteriorInvariants
end

section
namespace ExteriorInvariants
open Finset

theorem good_sigma {K G C I : Type} [Field K] [Group G] [Fintype I] [DecidableEq I]
    {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] (d : C → ℕ)
    (R : ∀ c, G →* Matrix (Fin (d c)) (Fin (d c)) K) (c : ∀ i, J i → C)
    (h : ∀ i, Good d R (c i)) : Good d R (fun a : Sigma J => c a.1 a.2) := by
  classical
  choose x hne hswap hfix using h
  let C' := fun a : Sigma J => c a.1 a.2
  let e : Pairs d C' ≃ ∀ i, Pairs d (c i) :=
    Equiv.piCurry (fun i j => Fin (d (c i j)) × Fin (d (c i j)))
  let X := fun z : Pairs d C' => ∏ i, x i (e z i)
  refine ⟨X, ?_, ?_, ?_⟩
  · have hex (i : I) : ∃ v, x i v ≠ 0 := by
      by_contra! hn
      exact hne i (funext hn)
    choose v hv using hex
    intro he
    have hz := congrFun he (e.symm v)
    rw [show X (e.symm v) = ∏ i, x i (v i) by simp only [X, e.apply_symm_apply]] at hz
    exact (prod_ne_zero_iff.mpr (fun i _ => hv i)) hz
  · rintro z ⟨i,j⟩
    let z' := Function.update z (⟨i,j⟩ : Sigma J) (z ⟨i,j⟩).swap
    have hi : e z' i = Function.update (e z i) j ((e z i) j).swap := by
      funext k
      change z' ⟨i,k⟩ = _
      by_cases hk : k = j
      · subst k
        rw [Function.update_self, show z' ⟨i,j⟩ = _ from Function.update_self ..]
        rfl
      · rw [Function.update_of_ne hk]
        exact Function.update_of_ne (show (⟨i,k⟩ : Sigma J) ≠ ⟨i,j⟩ by simp [hk]) _ _
    have ho (l : I) (hl : l ≠ i) : e z' l = e z l := by
      funext k
      exact Function.update_of_ne (show (⟨l,k⟩ : Sigma J) ≠ ⟨i,j⟩ by
        intro h
        exact hl (congrArg Sigma.fst h)) _ _
    change (∏ l, x l (e z' l)) = -(∏ l, x l (e z l))
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ (fun l => x l (e z l))
      (mem_univ i), hi, hswap i, neg_mul]
    congr 2
    exact prod_congr rfl (fun l hl => congrArg (x l) (ho l (mem_erase.mp hl).1))
  · intro g w
    let F := fun i (v : Pairs d (c i)) =>
      x i v * ∏ j, R (c i j) g (e w i j).1 (v j).1 * R (c i j) g (e w i j).2 (v j).2
    calc
      _ = ∑ z : Pairs d C', ∏ i, F i (e z i) := by
        apply sum_congr rfl
        intro z _
        rw [Fintype.prod_sigma]
        simp only [X, F, prod_mul_distrib]
        rfl
      _ = ∑ z : ∀ i, Pairs d (c i), ∏ i, F i (z i) :=
        Equiv.sum_comp e (fun z => ∏ i, F i (z i))
      _ = ∏ i, ∑ v, F i v := (Fintype.prod_sum F).symm
      _ = X w := prod_congr rfl (fun i _ => hfix i g (e w i))

end ExteriorInvariants
end

section
namespace ExteriorInvariants

theorem good_repeat {K G C I : Type} [Field K] [Group G]
    [Fintype I] [DecidableEq I] (d : C → ℕ)
    (R : ∀ c, G →* Matrix (Fin (d c)) (Fin (d c)) K)
    (c : C) (m : ℕ) (hm : Fintype.card I ∣ m) (h : Good d R (fun _ : I => c)) :
    Good d R (fun _ : Fin m => c) := by
  obtain ⟨k,rfl⟩ := hm
  let e : (Σ _ : Fin k, I) ≃ Fin (Fintype.card I * k) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma,Nat.mul_comm])
  refine good_reindex d R _ e ?_
  exact good_sigma (J := fun _ : Fin k => I) d R (fun _ _ => c) (fun _ => h)

end ExteriorInvariants
end

section
namespace ExteriorInvariants

open Matrix

variable {K : Type} [Field K] {n : ℕ}

def altEntry (K : Type) [Field K] (p : Fin n × Fin n) (i : W n) : K :=
  (if p = i.val then 1 else 0) - (if p = i.val.swap then 1 else 0)

def volumeM (K : Type) [Field K] (z : W n → Fin n × Fin n) : Matrix (W n) (W n) K :=
  Matrix.of fun j i => altEntry K (z i) j

theorem vol_one (K : Type) [Field K] (n : ℕ) :
    volumeM K (fun i : W n => i.val) = 1 := by
  ext j i
  have h : i.val ≠ j.val.swap := by
    intro he
    have hi := i.property
    rw [he] at hi
    exact (not_lt_of_ge j.property.le) hi
  simp only [volumeM,Matrix.of_apply,altEntry,ite_eq_right h,sub_zero,Matrix.one_apply]
  simp only [← Subtype.ext_iff,eq_comm]

theorem vol_swap (K : Type) [Field K] (z : W n → Fin n × Fin n) (i : W n) :
    (volumeM K (Function.update z i (z i).swap)).det = -(volumeM K z).det := by
  have upd : volumeM K (Function.update z i (z i).swap) =
      (volumeM K z).updateCol i ((-1 : K) • fun j => (volumeM K z) j i) := by
    ext j l
    by_cases hl : l = i
    · subst l
      simp only [volumeM,Matrix.of_apply,Function.update_self,Matrix.updateCol_self,
        Pi.smul_apply,smul_eq_mul,neg_one_mul,altEntry]
      have e : (z i).swap = j.val ↔ z i = j.val.swap := by
        constructor <;> intro h <;> simpa using congrArg Prod.swap h
      simp only [e,Prod.swap_inj,neg_sub]
    · simp only [volumeM,Matrix.of_apply,Function.update_of_ne hl,Matrix.updateCol_ne hl]
  rw [upd,Matrix.det_updateCol_smul,Matrix.updateCol_eq_self,neg_one_mul]

theorem row_contract (A : Matrix (Fin n) (Fin n) K) (p : Fin n × Fin n) (j : W n) :
    (∑ z : Fin n × Fin n, altEntry K z j * (A p.1 z.1 * A p.2 z.2)) =
      ∑ l : W n, altEntry K p l * wedge A l j := by
  have hp : (∑ z : Fin n × Fin n, altEntry K z j * (A p.1 z.1 * A p.2 z.2)) =
      A p.1 j.val.1 * A p.2 j.val.2 - A p.1 j.val.2 * A p.2 j.val.1 := by
    simp [altEntry,sub_mul,Finset.sum_sub_distrib,ite_mul]
  rw [hp]
  let f (u : Fin n × Fin n) := A u.1 j.val.1 * A u.2 j.val.2 - A u.1 j.val.2 * A u.2 j.val.1
  have hdiag (i : Fin n) : f (i,i) = 0 := by simp [f,mul_comm]
  have hs (u : Fin n × Fin n) : f u.swap = -f u := by
    simp only [f,Prod.fst_swap,Prod.snd_swap]
    ring
  calc
    _ = ∑ u : Fin n × Fin n, if p = u then f u else 0 := by simp [f]
    _ = _ := by
      rw [sum_pairs]
      simp only [hdiag,ite_self,Finset.sum_const_zero,add_zero]
      apply Finset.sum_congr rfl
      intro l _
      rw [hs]
      change _ = ((if p = l.val then 1 else 0) - (if p = l.val.swap then 1 else 0)) * f l.val
      split_ifs <;> ring

theorem vol_transform (A : Matrix (Fin n) (Fin n) K) (hA : (wedge A).det = 1)
    (w : W n → Fin n × Fin n) :
    (∑ z : W n → Fin n × Fin n, (volumeM K z).det * ∏ i : W n,
      (A (w i).1 (z i).1 * A (w i).2 (z i).2)) = (volumeM K w).det := by
  have he : ((wedge A)ᵀ * volumeM K w).det = (volumeM K w).det := by
    rw [Matrix.det_mul,Matrix.det_transpose,hA,one_mul]
  refine Eq.trans ?_ he
  simp only [Matrix.det_apply',Finset.sum_mul,Matrix.mul_apply,Matrix.transpose_apply,
    volumeM, Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [mul_assoc,← Finset.prod_mul_distrib,← Finset.mul_sum]
  congr 1
  let f (i : W n) (p : Fin n × Fin n) :=
    altEntry K p (σ i) * (A (w i).1 p.1 * A (w i).2 p.2)
  refine (Fintype.prod_sum f).symm.trans ?_
  apply Finset.prod_congr rfl
  intro i _
  exact (row_contract A (w i) (σ i)).trans
    (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem good_volume {G C : Type} [Group G] (d : C → ℕ)
    (R : ∀ c, G →* Matrix (Fin (d c)) (Fin (d c)) K) (c : C)
    (h : ∀ g, (wedge (R c g)).det = 1) : Good d R (fun _ : W (d c) => c) := by
  refine ⟨fun z => (volumeM K z).det,?_,vol_swap K,fun g w => vol_transform (R c g) (h g) w⟩
  intro he
  have h0 : (volumeM K (fun i : W (d c) => i.val)).det = 0 := congrFun he _
  rw [vol_one,Matrix.det_one] at h0
  exact one_ne_zero h0

end ExteriorInvariants
end

end GoldbachCircleToolkit
