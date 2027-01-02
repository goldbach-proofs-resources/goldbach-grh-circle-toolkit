/-
Pure-Mathlib spacing, volume, budget, cubic-scan, and radial-block density toolkit for
short-window Hecke-shadow estimates.

Attribution: adapted from the contributor's own closed upstream PR
`CGandGameEngineLearner/goldbach-proofs#11346` (`Conjectures/Goldbach/PoleLong/`, Apache-2.0).
Full provenance lives in `docs/attribution.d/HeckePoleScanKit.md`.
-/

import Mathlib
import GoldbachCircleToolkit.HeckePoleBaseKit
import GoldbachCircleToolkit.HeckePoleRepairRadialKit

set_option linter.concreteInstances false

namespace GoldbachCircleToolkit.HeckePoleLong
-- === Section: ScanSpacing ===
section
/- Separation of distinct real labels, including opposite signs and zeros.
No nonvanishing conjecture about Ramanujan's coefficients is required. -/
noncomputable section
namespace HeckeShadow.Scan

private theorem integer_lower {x : ℝ} (hx : x ≠ 0) (hi : ∃ a : ℤ, x = a) : 1 ≤ |x| := by
  obtain ⟨a,rfl⟩ := hi
  exact_mod_cast Int.one_le_abs (by exact_mod_cast hx : a ≠ 0)

theorem real_spacing {x y C : ℝ} (hp : 0 < C) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hi : ∃ a : ℤ, C*x^2 = a) (hj : ∃ b : ℤ, C*y^2 = b) (hne : x ≠ y) :
    1 ≤ 2*C*|x-y| := by
  rcases eq_or_ne (x^2) (y^2) with he|he
  · have hxy : x = -y := (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left hne
    have hn : x ≠ 0 := fun hz => hne (by linarith)
    have h := integer_lower (mul_ne_zero hp.ne' (pow_ne_zero 2 hn)) hi
    rw [abs_of_pos (by positivity : 0 < C*x^2)] at h
    rw [show x-y = 2*x by linarith, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    have ht : x^2 ≤ |x| := by nlinarith [sq_abs x,abs_nonneg x]
    nlinarith [mul_le_mul_of_nonneg_left ht hp.le, mul_nonneg hp.le (abs_nonneg x)]
  · have hz := integer_lower (mul_ne_zero hp.ne' (sub_ne_zero.mpr he)) (by
      obtain ⟨a,ha⟩ := hi
      obtain ⟨b,hb⟩ := hj
      exact ⟨a-b, by rw [mul_sub,ha,hb,Int.cast_sub]⟩)
    rw [sq_sub_sq,abs_mul,abs_of_pos hp,abs_mul] at hz
    have hb : |x+y| ≤ 2 := by linarith [abs_add_le x y]
    nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ C*|x-y|)]

theorem clears {p : ℕ} (hp : 0 < p) (q : ℕ) :
    ∃ a : ℤ, (4*(p:ℝ)^11*q^11)*value p^2 = a := by
  refine ⟨coeffTau p ^ 2 * (q:ℤ)^11,?_⟩
  have hpow : ((p:ℝ)^(11/2:ℝ))^2 = (p:ℝ)^11 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p)]
    norm_num
  unfold value
  rw [div_pow,mul_pow,hpow]
  push_cast
  field_simp
  ring

def gap (N : ℕ) := (8 * (N:ℝ)^22)⁻¹

theorem gap_pos {N : ℕ} (hN : 1 ≤ N) : 0 < gap N := by unfold gap; positivity

theorem gap_le {N : ℕ} (hN : 1 ≤ N) : gap N ≤ 1 := by
  have hx : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  exact inv_le_one_of_one_le₀ (by linarith [one_le_pow₀ (n:=22) hx] : 1 ≤ 8*(N:ℝ)^22)

theorem value_gap [HeckeShadow.HeckeDeligneData] {N p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp' : p ≤ N) (hq' : q ≤ N)
    (hne : value p ≠ value q) : gap N ≤ |value p - value q| := by
  have h₁ := hp.pos
  have h₂ := hq.pos
  have h₃ := h₁.trans_le hp'
  have hi := clears h₁ q
  have hj := clears h₂ p
  rw [mul_right_comm (4:ℝ)] at hj
  have hh := real_spacing (by positivity) (prime_value_bound hp) (prime_value_bound hq) hi hj hne
  rw [gap,← one_div,div_le_iff₀ (by positivity),mul_comm]
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  rw [show 8*(N:ℝ)^22 = 2*(4*(N:ℝ)^11*N^11) by ring]
  gcongr

end HeckeShadow.Scan
end
end
-- === Section: ScanVolume ===
section
/- Bounds for the absolute Vandermonde sums of actual Hecke labels.
The lower bound uses one tuple with distinct labels. -/
noncomputable section
namespace HeckeShadow.Scan
open Finset Matrix HeckeVolume Partial
open scoped Classical

def Bounded (N : ℕ) (F : Finset ℕ) := ∀ p ∈ F, Nat.Prime p ∧ p ≤ N

theorem Bounded.subset {N : ℕ} {F S : Finset ℕ} (h : Bounded N F) (hs : S ⊆ F) :
    Bounded N S := fun p hp => h p (hs hp)

theorem Bounded.card {N : ℕ} {F : Finset ℕ} (h : Bounded N F) : F.card ≤ N := by
  have hs : F ⊆ Icc 1 N := fun p hp => mem_Icc.mpr ⟨(h p hp).1.pos,(h p hp).2⟩
  simpa using card_le_card hs

variable {N k : ℕ} {F : Finset ℕ}

theorem minor_prod (u : Fin k → ℕ) :
    minor (powers k value) u =
      ∏ i : Fin k, ∏ j ∈ Ioi i, |value (u j)-value (u i)| := by
  change |(vandermonde (value ∘ u)).det| = _
  simp only [det_vandermonde,abs_prod,Function.comp_apply]

theorem minor_le [HeckeShadow.HeckeDeligneData] (h : Bounded N F) (u : Fin k → ℕ) (hu : ∀ i, u i ∈ F) :
    minor (powers k value) u ≤ (2:ℝ)^(k^2) := by
  rw [minor_prod,sq,pow_mul,show ∀ x : ℝ, (x^k)^k = ∏ _i : Fin k, x^k by simp]
  refine prod_le_prod₀ (fun _ _ => prod_nonneg (fun _ _ => abs_nonneg _)) ?_
  intro i _
  have hh (j : Fin k) : |value (u j)-value (u i)| ≤ 2 := by
    linarith [abs_sub (value (u j)) (value (u i)),
      prime_value_bound (h _ (hu j)).1,prime_value_bound (h _ (hu i)).1]
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hh j)).trans ?_
  rw [prod_const]
  exact pow_le_pow_right₀ (by norm_num) (by simpa using card_le_univ (Ioi i))

theorem vol_le [HeckeShadow.HeckeDeligneData] (h : Bounded N F) (k : ℕ) :
    vol (powers k value) F ≤ (N:ℝ)^k * 2^(k^2) := by
  refine (sum_le_sum (s:=tuples k F) fun u hu => minor_le h u
    (Fintype.mem_piFinset.mp hu)).trans ?_
  rw [sum_const,nsmul_eq_mul,tuples,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,
    Nat.cast_pow]
  have := h.card
  gcongr

theorem minor_ge [HeckeShadow.HeckeDeligneData] (hN : 1 ≤ N) (h : Bounded N F)
    (u : Fin k → ℕ) (hu : ∀ i, u i ∈ F) (he : Function.Injective (value ∘ u)) :
    (gap N)^(k^2) ≤ minor (powers k value) u := by
  rw [minor_prod,sq,pow_mul,show ∀ x : ℝ, (x^k)^k = ∏ _i : Fin k, x^k by simp]
  refine prod_le_prod₀ (fun _ _ => pow_nonneg (gap_pos hN).le _) ?_
  intro i _
  refine le_trans (pow_le_pow_of_le_one (gap_pos hN).le (gap_le hN)
    (show (Ioi i).card ≤ k by simpa using card_le_univ (Ioi i))) ?_
  rw [← prod_const]
  refine prod_le_prod₀ (fun _ _ => (gap_pos hN).le) fun j hj => ?_
  obtain ⟨ha,hb⟩ := h _ (hu j)
  obtain ⟨hc,hd⟩ := h _ (hu i)
  exact value_gap ha hc hb hd (fun hji => (mem_Ioi.mp hj).ne' (he hji))

theorem vol_ge [HeckeShadow.HeckeDeligneData] (hN : 1 ≤ N) (h : Bounded N F) (hk : k ≤ (F.image value).card) :
    (gap N)^(k^2) ≤ vol (powers k value) F := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card (F.image value) by simpa using hk)
  choose u hu he using fun i => mem_image.mp (e i).property
  have hi : Function.Injective (value ∘ u) := by
    intro i j hij
    apply e.injective
    exact Subtype.ext ((he i).symm.trans (hij.trans (he j)))
  exact (minor_ge hN h u hu hi).trans
    (single_le_sum (f:=minor (powers k value)) (fun _ _ => abs_nonneg _)
      (show u ∈ tuples k F from Fintype.mem_piFinset.mpr hu))

end HeckeShadow.Scan
end
end
-- === Section: ScanBudget ===
section
/- If every nonempty subset has an uncertified point, the set is small.
Only a single bad endpoint is needed at each deletion, and the endpoint
may depend on the subset. -/
noncomputable section
namespace HeckeShadow.Scan
open Finset HeckeVolume Partial
open scoped Classical

def width (D : ℕ) := 2*D+1
def start (D : ℕ) := threshold D * width D
def volume (D : ℕ) (F : Finset ℕ) := vol (powers (width D) value) F

def Obstructed (D : ℕ) (F : Finset ℕ) : Prop :=
  ∀ S ⊆ F, S.Nonempty → ∃ p ∈ S, ¬ certified D S p

variable {D N : ℕ} {F S : Finset ℕ}

theorem threshold_pos (D : ℕ) : 0 < threshold D := by unfold threshold; positivity

theorem start_pos (D : ℕ) : 0 < start D :=
  Nat.mul_pos (threshold_pos D) (by unfold width; omega)

theorem Obstructed.subset (h : Obstructed D F) (hs : S ⊆ F) : Obstructed D S :=
  fun T ht => h T (ht.trans hs)

theorem Obstructed.rank (h : Obstructed D F) (hc : start D ≤ F.card) :
    width D ≤ (F.image value).card := by
  have hb : F.card ≤ threshold D * (F.image value).card := by
    apply card_le_mul_card_image_of_maps_to (fun i hi => mem_image_of_mem value hi)
    intro y _
    by_contra! hi
    let T := F.filter fun i => value i = y
    obtain ⟨p,hp,hn⟩ := h T (filter_subset _ _) (card_pos.mp ((threshold_pos D).trans hi))
    apply hn
    left
    have he : T.filter (fun i => value i = value p) = T :=
      filter_true_of_mem (fun i h => (mem_filter.mp h).2.trans (mem_filter.mp hp).2.symm)
    rw [he]
    exact hi.le
  exact Nat.le_of_mul_le_mul_left (hc.trans hb) (threshold_pos D)

theorem log_charge {x y B : ℝ} (hx : 0 < x) (hy : 0 < y) (hb : 0 ≤ B)
    (h : x < B*(x-y)) : 1 ≤ B*(Real.log x - Real.log y) := by
  have hl := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at hl
  have ha : 1 ≤ B*(1-y/x) := by
    rw [one_sub_div hx.ne',← mul_div_assoc,le_div_iff₀ hx,one_mul]
    exact h.le
  exact ha.trans (mul_le_mul_of_nonneg_left (by linarith) hb)

theorem Obstructed.scan [HeckeShadow.HeckeDeligneData] (hN : 1 ≤ N) (h : Obstructed D F) (hb : Bounded N F)
    (hc : start D ≤ F.card) :
    (F.card:ℝ) ≤ start D + (threshold D:ℝ) *
      (Real.log (volume D F) - Real.log ((gap N)^(width D ^ 2))) := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    have hg : 0 < gap N ^ (width D ^ 2) := pow_pos (gap_pos hN) _
    have hl : gap N ^ (width D ^ 2) ≤ volume D F := vol_ge hN hb (h.rank hc)
    rcases hc.eq_or_lt with hc|hc
    · rw [← hc]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity)
        (sub_nonneg.mpr (Real.log_le_log hg hl)))
    obtain ⟨p,hp,hp'⟩ := h F (Subset.refl _) (card_pos.mp ((start_pos D).trans hc))
    have hs := erase_subset p F
    have he : start D ≤ (F.erase p).card := by rw [card_erase_of_mem hp]; omega
    have ho := h.subset hs
    have hm := hb.subset hs
    have hh := ih (F.erase p) (erase_ssubset hp) ho hm he
    have hy : 0 < volume D (F.erase p) := hg.trans_le (vol_ge hN hm (ho.rank he))
    have hx := hg.trans_le hl
    have hu : volume D F < (threshold D:ℝ) * (volume D F - volume D (F.erase p)) := by
      by_contra! hv
      exact hp' (.inr ⟨F,Subset.refl _,hp,width D,le_rfl,hx,hv⟩)
    have hd := log_charge hx hy (Nat.cast_nonneg _) hu
    have hcard : (F.card:ℝ) = (F.erase p).card + (1:ℝ) := by
      exact_mod_cast (card_erase_add_one hp).symm
    linarith

def cost (N D : ℕ) : ℝ :=
  start D + (threshold D:ℝ) * (Real.log ((N:ℝ)^(width D) * 2^(width D ^ 2)) -
    Real.log ((gap N)^(width D ^ 2)))

theorem Obstructed.bound [HeckeShadow.HeckeDeligneData] (hN : 1 ≤ N) (h : Obstructed D F) (hb : Bounded N F) :
    (F.card:ℝ) ≤ cost N D := by
  have hg : 0 < gap N ^ (width D ^ 2) := pow_pos (gap_pos hN) _
  rcases le_total (start D) F.card with hc|hc
  · have hp : 0 < volume D F := hg.trans_le (vol_ge hN hb (h.rank hc))
    refine (h.scan hN hb hc).trans ?_
    unfold cost
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub (Real.log_le_log hp (vol_le hb _)) le_rfl) (by positivity))
  · have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
    have hm : (gap N)^(width D ^ 2) ≤ (N:ℝ)^(width D) * 2^(width D ^ 2) :=
      (pow_le_one₀ (gap_pos hN).le (gap_le hN)).trans
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn) (one_le_pow₀ (by norm_num)))
    exact (Nat.cast_le.mpr hc).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.log_le_log hg hm))))

end HeckeShadow.Scan
end
end
-- === Section: ScanBlock ===
section
/- A single set covers all exceptional endpoints in a dyadic block.
Within one residue class the leftmost point of a left subset, or the
rightmost point of a right subset, witnesses the obstruction. -/
noncomputable section
namespace HeckeShadow.Scan
open Finset HeckeVolume Partial
open scoped Classical

theorem degree_mono {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) : deg m ≤ deg n := by
  have hl := Real.log_le_log (by positivity : 0 < (m:ℝ)) (Nat.cast_le.mpr h)
  exact Nat.mul_le_mul_left _ (Nat.floor_mono
    (Real.rpow_le_rpow (Real.log_natCast_nonneg m) hl (by norm_num : (0:ℝ) ≤ 1/8)))

theorem cert_mono {d D p : ℕ} {S F : Finset ℕ} (hd : d ≤ D) (hs : S ⊆ F)
    (h : certified D S p) : certified d F p := by
  have ht : threshold d ≤ threshold D := by unfold threshold; gcongr
  rcases h with ha|⟨T,hT,hp,k,hk,hv,hw⟩
  · exact .inl (ht.trans (ha.trans (card_le_card (filter_subset_filter _ hs))))
  · right
    refine ⟨T,hT.trans hs,hp,k,by omega,hv,?_⟩
    have hm : vol (powers k value) (T.erase p) ≤ vol (powers k value) T :=
      sum_le_sum_of_subset_of_nonneg
        (fun u hu => Fintype.mem_piFinset.mpr fun i => mem_of_mem_erase (Fintype.mem_piFinset.mp hu i))
        (fun _ _ _ => abs_nonneg _)
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (sub_nonneg.mpr hm)).trans hw

def pool (X : ℕ) := (Icc X (2*X)).biUnion exceptions
def fibre (X : ℕ) (a : Fin 30) := (pool X).filter fun p => tag p = a
def left (X : ℕ) (a : Fin 30) := (fibre X a).filter fun p => 3*p ≤ 2*X
def right (X : ℕ) (a : Fin 30) := (fibre X a).filter fun p => ¬ 3*p ≤ 2*X

variable {X p : ℕ} {a : Fin 30}

theorem witness (hp : p ∈ pool X) :
    ∃ n : ℕ, X ≤ n ∧ n ≤ 2*X ∧ p ∈ central n ∧
      ¬ certified (deg n) (cls (central n) (tag p)) p := by
  obtain ⟨n,hn,he⟩ := mem_biUnion.mp hp
  exact ⟨n,(mem_Icc.mp hn).1,(mem_Icc.mp hn).2,mem_filter.mp he⟩

theorem pool_info (hp : p ∈ pool X) : p.Prime ∧ X ≤ 3*p ∧ 3*p ≤ 4*X := by
  obtain ⟨n,h₁,h₂,h,_⟩ := witness hp
  obtain ⟨hi,pr⟩ := mem_filter.mp h
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  exact ⟨pr,by omega,by omega⟩

theorem pool_bounded (X : ℕ) : Bounded (2*X) (pool X) := by
  intro p hp
  obtain ⟨h,_,h'⟩ := pool_info hp
  exact ⟨h,by omega⟩

theorem left_bad (hx : 1 ≤ X) (a : Fin 30) : Obstructed (deg (2*X)) (left X a) := by
  intro S hs hne
  obtain ⟨p,hp,hmin⟩ := S.exists_min_image id hne
  obtain ⟨hpa,_⟩ := mem_filter.mp (hs hp)
  obtain ⟨hu,ht⟩ := mem_filter.mp hpa
  obtain ⟨n,hl,hr,hn,he⟩ := witness hu
  refine ⟨p,hp,fun h => he (cert_mono (degree_mono (hx.trans hl) hr) ?_ h)⟩
  intro q hq
  have hpq : p ≤ q := hmin q hq
  obtain ⟨hqa,h₁⟩ := mem_filter.mp (hs hq)
  obtain ⟨hv,ht'⟩ := mem_filter.mp hqa
  have hb := (mem_Icc.mp (mem_filter.mp hn).1).1
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(pool_info hv).1⟩,?_⟩
  exact congrArg Fin.val (ht'.trans ht.symm)

theorem right_bad (hx : 1 ≤ X) (a : Fin 30) : Obstructed (deg (2*X)) (right X a) := by
  intro S hs hne
  obtain ⟨p,hp,hmax⟩ := S.exists_max_image id hne
  obtain ⟨hpa,_⟩ := mem_filter.mp (hs hp)
  obtain ⟨hu,ht⟩ := mem_filter.mp hpa
  obtain ⟨n,hl,hr,hn,he⟩ := witness hu
  refine ⟨p,hp,fun h => he (cert_mono (degree_mono (hx.trans hl) hr) ?_ h)⟩
  intro q hq
  have hqp : q ≤ p := hmax q hq
  obtain ⟨hqa,h₁⟩ := mem_filter.mp (hs hq)
  obtain ⟨hv,ht'⟩ := mem_filter.mp hqa
  have hb := (mem_Icc.mp (mem_filter.mp hn).1).2
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(pool_info hv).1⟩,?_⟩
  exact congrArg Fin.val (ht'.trans ht.symm)

theorem pool_card [HeckeShadow.HeckeDeligneData] (hx : 1 ≤ X) :
    ((pool X).card:ℝ) ≤ 60 * cost (2*X) (deg (2*X)) := by
  have hn : 1 ≤ 2*X := by omega
  have he (a : Fin 30) : ((fibre X a).card:ℝ) ≤ 2*cost (2*X) (deg (2*X)) := by
    have hs : Bounded (2*X) (fibre X a) := (pool_bounded X).subset (filter_subset _ _)
    have h₁ := (left_bad hx a).bound hn (hs.subset (filter_subset _ _))
    have h₂ := (right_bad hx a).bound hn (hs.subset (filter_subset _ _))
    have hh : (left X a).card + (right X a).card = (fibre X a).card :=
      card_filter_add_card_filter_not (s:=fibre X a) (fun p => 3*p ≤ 2*X)
    rw [← hh, Nat.cast_add]
    linarith
  have ht : (pool X).card = ∑ a : Fin 30, (fibre X a).card :=
    card_eq_sum_card_fiberwise (f := tag) (fun _ _ => mem_univ _)
  rw [ht,Nat.cast_sum]
  refine (sum_le_sum (fun a _ => he a)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

def failures (X : ℕ) := (Icc X (2*X)).filter fun n => ¬ GoalAt n

theorem failures_card [HeckeShadow.HeckeDeligneData] (hx : 93 ≤ X) :
    ((failures X).card:ℝ) ≤ (60 * cost (2*X) (deg (2*X)))^2 := by
  have h : (failures X).card ≤ (pool X).card^2 := failures_in_block _ _
    (fun _ hn => hx.trans (mem_Icc.mp hn).1)
    (fun n hn _ hp => mem_biUnion.mpr ⟨n,hn,hp⟩)
  exact (show ((failures X).card:ℝ) ≤ ((pool X).card:ℝ)^2 by exact_mod_cast h).trans
    (pow_le_pow_left₀ (by positivity) (pool_card (by omega)) _)

end HeckeShadow.Scan
end
end
-- === Section: RadialBlocks ===
section
/- Samples in the common part of a block control every polynomial
needed by every central interval in that block. -/
noncomputable section
namespace HeckeShadow.Radial
open Finset Partial Polynomial Filter
open scoped Classical

def filled (Y : ℕ) (F : Finset ℕ) : Prop :=
  ∀ j ∈ range (deg Y+1), 8*cap Y ≤ (window angle F (deg Y+1) j).card

def core (X Y : ℕ) (a : Fin 30) :=
  cls ((Icc ((Y+2)/3) ((2*X)/3)).filter Nat.Prime) a

def full (X Y : ℕ) : Prop :=
  ∀ a : Fin 30, a.val.Coprime 30 → filled Y (core X Y a)

theorem core_subset {X Y n : ℕ} (hx : X ≤ n) (hy : n ≤ Y) (a : Fin 30) :
    core X Y a ⊆ cls (central n) a := by
  intro p hp
  obtain ⟨hp,ha⟩ := mem_filter.mp hp
  obtain ⟨hp,hpr⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Icc.mp hp
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hpr⟩,ha⟩

theorem sampling_at_prime [HeckeShadow.HeckeDeligneData] {Y p : ℕ} {F : Finset ℕ}
    (hf : ∀ i ∈ F, Nat.Prime i) (h : filled Y F) (hp : Nat.Prime p)
    {g : ℝ[X]} (hg : g.natDegree ≤ deg Y) :
    (cap Y:ℝ) * (eval (value p) g)^2 ≤ ∑ i ∈ F, (eval (value i) g)^2 := by
  obtain ⟨c,hc⟩ := represent (Nat.lt_succ_of_le hg)
  have he {i : ℕ} (hi : Nat.Prime i) :
      eval (value i) g = series (deg Y+1) c (angle i) := by
    obtain ⟨hl,hr⟩ := abs_le.mp (prime_value_bound hi)
    rw [← hc,angle,Real.cos_arccos hl hr]
  rw [he hp]
  refine (sampling (Nat.succ_pos _) h c (angle p)).trans_eq ?_
  exact sum_congr rfl fun i hi => by rw [he (hf i hi)]

theorem drop_from_core [HeckeShadow.HeckeDeligneData] {n Y p : ℕ} {F : Finset ℕ} (hn : 93 ≤ n) (hy : n ≤ Y)
    (hp : p ∈ central n) (hs : F ⊆ fibre n p) (h : filled Y F) : canDrop n p := by
  by_contra hd
  obtain ⟨g,hg,q,hq,hb⟩ := peak hn hp hd
  have hdeg := Scan.degree_mono (by omega : 1 ≤ n) hy
  have hcap : cap n ≤ cap Y := by unfold cap; omega
  have prime : ∀ i ∈ F, Nat.Prime i := fun _ hi =>
    (mem_filter.mp (mem_filter.mp (hs hi)).1).2
  have h₁ {i : ℕ} (hi : i ∈ central n) :
      (cap n:ℝ) * (eval (value i) g)^2 ≤ ∑ j ∈ fibre n p, (eval (value j) g)^2 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcap) (sq_nonneg _)).trans
      ((sampling_at_prime prime h (mem_filter.mp hi).2 (hg.trans hdeg)).trans
        (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _))
  have hv := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (cap n))
    (sq_nonneg (|eval (value p) g| - |eval (value q) g|))
  rw [sub_sq,sq_abs,sq_abs] at hv
  linarith [h₁ hp,h₁ (mem_filter.mp hq).1]

theorem full.block [HeckeShadow.HeckeDeligneData] {X Y : ℕ} (h : full X Y) (hx : 93 ≤ X) :
    ∀ n ∈ Icc X Y, GoalAt n := by
  intro n hn
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  have hm := hx.trans hl
  apply goal_of_edgeTest hm
  intro p hp _
  exact Or.inl (drop_from_core hm hu hp (core_subset hl hu (tag p))
    (h (tag p) (reduced hm hp)))

def gridTest (k : ℕ) : Prop :=
  let b := 2^k
  full (2*b) (3*b) ∧ full (3*b) (4*b)

theorem grid_block [HeckeShadow.HeckeDeligneData] {k : ℕ} (hk : 93 ≤ 2*2^k) (h : gridTest k) :
    ∀ n ∈ Icc (2*2^k) (4*2^k), GoalAt n := by
  intro n hn
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  rcases le_total n (3*2^k) with h'|h'
  · exact h.1.block hk n (mem_Icc.mpr ⟨hl,h'⟩)
  · exact h.2.block (by omega) n (mem_Icc.mpr ⟨h',hu⟩)

theorem from_grid [HeckeShadow.HeckeDeligneData] (h : ∀ᶠ k : ℕ in atTop, gridTest k) :
    ∃ N : ℕ, ∀ n ≥ N, Even n → GoalAt n := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  refine ⟨max 186 (2*2^K),fun n hn _ => ?_⟩
  let k := Nat.log 2 (n/2)
  have hk : K ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
  have h₁ : 2^k ≤ n/2 := Nat.pow_log_le_self _ (by omega)
  have h₂ : n/2 < 2^k*2 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  exact grid_block (k:=k) (by omega) (hK k hk) n (mem_Icc.mpr ⟨by omega,by omega⟩)

end HeckeShadow.Radial
end
end
-- === Section: ScanCubic ===
section
/- An unconditional size bound for the exceptional set. Constants are
kept explicit for checking the exponent, with no attempt at optimisation. -/
noncomputable section
namespace HeckeShadow.Scan
open Finset Partial Filter

theorem cost_expand {N : ℕ} (hn : 1 ≤ N) (D : ℕ) :
    cost N D = (96*(width D:ℝ))^2 *
      (width D + (width D:ℝ)*Real.log N +
        (width D:ℝ)^2*(4*Real.log 2 + 22*Real.log N)) := by
  have hp : 0 < (N:ℝ) := by positivity
  have ht : (threshold D:ℝ) = (96*(width D:ℝ))^2 := by
    unfold threshold width
    push_cast
    ring
  rw [cost,start,Nat.cast_mul,ht,Real.log_mul (by positivity) (by positivity),gap,
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_inv,
    Real.log_mul (by norm_num) (by positivity),Real.log_pow,
    show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
  push_cast
  ring

theorem cost_upper {N : ℕ} (hn : 1 ≤ N) (hl : 1 ≤ Real.log N) (D : ℕ) :
    cost N D ≤ 30*96^2 * (width D:ℝ)^4 * Real.log N := by
  rw [cost_expand hn]
  let k := (width D:ℝ)
  have hk : 1 ≤ k := by unfold k; exact_mod_cast (show 1 ≤ width D by unfold width; omega)
  have hk' : k ≤ k^2 := by nlinarith
  have hh : k^2 ≤ k^2 * Real.log N := le_mul_of_one_le_right (sq_nonneg _) hl
  have hu : k * Real.log N ≤ k^2 * Real.log N :=
    mul_le_mul_of_nonneg_right hk' (by linarith)
  have hb : 4*Real.log 2 + 22*Real.log N ≤ 26*Real.log N := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hm : k + k * Real.log N + k^2 * (4*Real.log 2 + 22*Real.log N) ≤
      30 * k^2 * Real.log N := by
    linarith [mul_le_mul_of_nonneg_left hb (sq_nonneg k),sq_nonneg k]
  refine (mul_le_mul_of_nonneg_left hm (sq_nonneg (96*k))).trans_eq ?_
  unfold k
  ring

theorem width_bound {N : ℕ} (hl : 1 ≤ Real.log N) :
    (width (deg N):ℝ)^8 ≤ 5^8 * Real.log N := by
  let x := Real.log N
  let y := x ^ (1/8:ℝ)
  have hx : 1 ≤ x := hl
  have hy : 1 ≤ y := Real.one_le_rpow hx (by norm_num)
  have h₁ : (width (deg N):ℝ) ≤ 5*y := by
    have hf : (⌊y⌋₊:ℝ) ≤ y := Nat.floor_le (by linarith)
    unfold width deg
    push_cast
    change 2*(2*(⌊y⌋₊:ℝ))+1 ≤ 5*y
    linarith
  refine (pow_le_pow_left₀ (by positivity) h₁ 8).trans_eq ?_
  unfold y
  rw [mul_pow,← Real.rpow_mul_natCast (by linarith : 0 ≤ x)]
  norm_num [x]

def constant : ℝ := (60*30*96^2)^2 * 5^8

theorem log_large {X : ℕ} (hx : 93 ≤ X) : 1 ≤ Real.log ((2*X:ℕ):ℝ) := by
  have hh : (3:ℝ) ≤ ((2*X:ℕ):ℝ) := by exact_mod_cast (show 3 ≤ 2*X by omega)
  exact (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hh)

theorem pool_squared [HeckeShadow.HeckeDeligneData] {X : ℕ} (hx : 93 ≤ X) :
    ((pool X).card:ℝ)^2 ≤ constant * Real.log (2*X)^3 := by
  let N := 2*X
  have hn : 1 ≤ N := by unfold N; omega
  have hl : 1 ≤ Real.log N := log_large hx
  have ht : ((pool X).card:ℝ) ≤
      60 * (30*96^2*(width (deg N):ℝ)^4 * Real.log N) :=
    (pool_card (by omega : 1 ≤ X)).trans
      (mul_le_mul_of_nonneg_left (cost_upper hn hl _) (by norm_num))
  calc
    _ ≤ (60 * (30*96^2*(width (deg N):ℝ)^4 * Real.log N))^2 :=
      pow_le_pow_left₀ (by positivity) ht _
    _ = (60*30*96^2)^2 * ((width (deg N):ℝ)^8) * (Real.log N)^2 := by ring
    _ ≤ (60*30*96^2)^2 * (5^8 * Real.log N) * (Real.log N)^2 := by
      have := width_bound hl
      gcongr
    _ = _ := by unfold constant N; push_cast; ring

theorem failures_cubic [HeckeShadow.HeckeDeligneData] {X : ℕ} (hx : 93 ≤ X) :
    ((failures X).card:ℝ) ≤ constant * Real.log (2*X)^3 := by
  have h : (failures X).card ≤ (pool X).card^2 := failures_in_block _ _
    (fun _ hn => hx.trans (mem_Icc.mp hn).1)
    (fun n hn _ hp => mem_biUnion.mpr ⟨n,hn,hp⟩)
  exact (show ((failures X).card:ℝ) ≤ ((pool X).card:ℝ)^2 by exact_mod_cast h).trans
    (pool_squared hx)

end HeckeShadow.Scan
end
end
-- === Section: ScanDensity ===
section
/- Count exact failures below an arbitrary cutoff and then restrict to
the first N positive even integers. The density statement has no analytic
number theory premise beyond the project dependencies. -/
noncomputable section
namespace HeckeShadow.Scan
open Finset Filter
open scoped Classical Topology

def initial (N : ℕ) := (range N).filter fun n => ¬ GoalAt n

def allCost := constant / Real.log 2

theorem constant_pos : 0 < constant := by unfold constant; positivity
theorem allCost_pos : 0 < allCost :=
  div_pos constant_pos (Real.log_pos (by norm_num))

theorem quartic_step {x y : ℝ} (hy : 0 ≤ y) (hx : Real.log 2 + y ≤ x) :
    allCost * y^4 + constant * x^3 ≤ allCost * x^4 := by
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hm : y ≤ x := by linarith
  have hp : 0 ≤ x := hy.trans hm
  have hh : y^4 ≤ y*x^3 := by
    rw [show y^4 = y*y^3 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hm _) hy
  have he : constant = allCost * Real.log 2 := (div_mul_cancel₀ constant hl.ne').symm
  rw [he,mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ allCost_pos.le
  linarith [mul_le_mul_of_nonneg_right hx (pow_nonneg hp 3)]

theorem halve (N : ℕ) :
    (initial N).card ≤ (initial (N/2)).card + (failures (N/2)).card := by
  have hs : initial N ⊆ initial (N/2) ∪ failures (N/2) := by
    intro n hn
    obtain ⟨h,hg⟩ := mem_filter.mp hn
    have h' := mem_range.mp h
    rcases lt_or_ge n (N/2) with hm|hm
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hm,hg⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,by omega⟩,hg⟩)
  exact (card_le_card hs).trans (card_union_le _ _)

theorem failures_quartic [HeckeShadow.HeckeDeligneData] (N : ℕ) :
    ((initial N).card:ℝ) ≤ 186 + allCost * Real.log N ^ 4 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases hn : N ≤ 186
    · have hu : (initial N).card ≤ 186 :=
        (card_le_card (filter_subset _ _)).trans (by rwa [card_range])
      exact (show ((initial N).card:ℝ) ≤ 186 by exact_mod_cast hu).trans
        (le_add_of_nonneg_right (mul_nonneg allCost_pos.le (by positivity)))
    have hl : 93 ≤ N/2 := by omega
    have ht := ih (N/2) (by omega)
    have h₁ : 0 < ((N/2:ℕ):ℝ) := by exact_mod_cast (show 0 < N/2 by omega)
    have h₂ : 2*((N/2:ℕ):ℝ) ≤ N := by exact_mod_cast (show 2*(N/2) ≤ N by omega)
    have hm := Real.log_le_log (by positivity) h₂
    have hz : 0 ≤ Real.log (2*((N/2:ℕ):ℝ)) := by
      exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*(N/2) by omega))
    have hd := (failures_cubic hl).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hm 3) constant_pos.le)
    rw [Real.log_mul (by norm_num) h₁.ne'] at hm
    have hq := quartic_step (Real.log_natCast_nonneg _) hm
    have hhalf := Nat.cast_le (α:=ℝ) |>.mpr (halve N)
    rw [Nat.cast_add] at hhalf
    linarith

def missed (N : ℕ) := (Icc 1 N).filter fun m => ¬ GoalAt (2*m)
def good (N : ℕ) := (Icc 1 N).filter fun m => GoalAt (2*m)

theorem missed_card [HeckeShadow.HeckeDeligneData] (N : ℕ) :
    ((missed N).card:ℝ) ≤ 186 + allCost * Real.log (4*N)^4 := by
  have hs : (missed N).image (fun m => 2*m) ⊆ initial (4*N) := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    obtain ⟨hb,he⟩ := mem_filter.mp hm
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hb
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩
  have hu := card_le_card hs
  rw [card_image_of_injective _ (by intro a b h; dsimp at h; omega)] at hu
  simpa using (Nat.cast_le (α:=ℝ) |>.mpr hu).trans (failures_quartic (4*N))

theorem missed_density [HeckeShadow.HeckeDeligneData] :
    Tendsto (fun N : ℕ => ((missed N).card:ℝ)/N) atTop (𝓝 0) := by
  have hx : Tendsto (fun N : ℕ => 4*(N:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num)
  have hr := ((isLittleO_log_rpow_rpow_atTop (↑(4:ℕ)) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero).comp hx
  have ht : Tendsto (fun N : ℕ => Real.log (4*N)^4/(4*(N:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_natCast, Real.rpow_one] using hr
  have ha : Tendsto (fun N : ℕ => (186:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun N : ℕ => (186:ℝ)/N + (4*allCost)*(Real.log (4*N)^4/(4*(N:ℝ))))
      atTop (𝓝 0) := by simpa using ha.add (ht.const_mul (4*allCost))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun N => by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  refine (div_le_div_of_nonneg_right (missed_card N) (Nat.cast_nonneg _)).trans_eq ?_
  field_simp

theorem density_one [HeckeShadow.HeckeDeligneData] :
    Tendsto (fun N : ℕ => ((good N).card:ℝ)/N) atTop (𝓝 1) := by
  have ht : Tendsto (fun N : ℕ => 1-((missed N).card:ℝ)/N) atTop (𝓝 1) := by
    simpa using missed_density.const_sub 1
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  have he : (good N).card + (missed N).card = N := by
    unfold good missed
    rw [card_filter_add_card_filter_not,Nat.card_Icc]
    omega
  rw [one_sub_div (by positivity : (N:ℝ) ≠ 0)]
  exact congrArg (· / (N:ℝ)) (sub_eq_of_eq_add (by exact_mod_cast he.symm))

end HeckeShadow.Scan
end
end
-- === Section: ScanEndpoint ===
section
/- Original pointwise constraints from TH-8002, without changing the
support, weights, or moments. Only the quantifier over cutoffs changes
in the density theorem. -/
noncomputable section
namespace HeckeShadow.Scan
open Finset Filter
open scoped Topology Classical

def taskAt (n : ℕ) : Prop := by
  classical
  exact
    let tau : ℕ → ℤ := fun n => ((Polynomial.X : Polynomial ℤ) *
      (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24)).coeff n
    let x := fun p : ℕ => (tau p : ℝ)/(2*(p:ℝ)^(11/2:ℝ))
    let P := (Finset.Icc ((n+2)/3) ((2*n)/3)).filter Nat.Prime
    let d := ⌊(Real.log n)^(1/8:ℝ)⌋₊
    ∃ h : ℕ → ℝ, (∀ p, 0 ≤ h p ∧ h p ≤ 3) ∧ (∀ p, p ∉ P → h p = 0) ∧
      (∀ p ∈ P, h p * h (n-p) = 0) ∧
      ∀ a : Fin 30, ∀ k : ℕ, k ≤ 2*d →
        let F := P.filter (fun p => p % 30 = a.val)
        (∑ p ∈ F, h p * Real.log p * (x p)^k) = ∑ p ∈ F, Real.log p * (x p)^k

theorem task_iff (n : ℕ) : taskAt n ↔ GoalAt n := Iff.rfl

theorem task_block [HeckeShadow.HeckeDeligneData] {X : ℕ} (hx : 93 ≤ X) :
    (((Icc X (2*X)).filter (fun n => Even n ∧ ¬ taskAt n)).card:ℝ) ≤
      constant * Real.log (2*X)^3 := by
  apply le_trans _ (failures_cubic hx)
  apply Nat.cast_le.mpr
  exact card_le_card (fun n h => mem_filter.mpr
    ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩)

theorem task_density [HeckeShadow.HeckeDeligneData] :
    Tendsto (fun N : ℕ => (((Icc 1 N).filter fun m => taskAt (2*m)).card:ℝ)/N)
      atTop (𝓝 1) := by
  simpa only [task_iff,good] using density_one

theorem window_missed [HeckeShadow.HeckeDeligneData] {X H : ℕ} (hx : 93 ≤ X) (hh : H ≤ X) :
    (((Icc X (X+H)).filter fun m => ¬ taskAt (2*m)).card:ℝ) ≤
      constant * Real.log (4*X)^3 := by
  let S := (Icc X (X+H)).filter fun m => ¬ taskAt (2*m)
  have hs : S.image (fun m => 2*m) ⊆ failures (2*X) := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    obtain ⟨hb,he⟩ := mem_filter.mp hm
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hb
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,he⟩
  have hu := card_le_card hs
  rw [card_image_of_injective _ (by intro a b h; dsimp at h; omega)] at hu
  have ht := (Nat.cast_le (α:=ℝ) |>.mpr hu).trans (failures_cubic (by omega))
  rwa [Nat.cast_mul,Nat.cast_ofNat,show 2*(2*(X:ℝ)) = 4*X by ring] at ht

theorem window_exists [HeckeShadow.HeckeDeligneData] {X H : ℕ} (hx : 93 ≤ X) (hh : H ≤ X)
    (hl : constant * Real.log (4*X)^3 < H+1) :
    ∃ m ∈ Icc X (X+H), taskAt (2*m) := by
  by_contra! h
  have ht := window_missed hx hh
  rw [filter_true_of_mem h,Nat.card_Icc,show X+H+1-X = H+1 by omega,
    Nat.cast_add,Nat.cast_one] at ht
  exact hl.not_ge ht

end HeckeShadow.Scan
end
end

end GoldbachCircleToolkit.HeckePoleLong
