import GoldbachCircleToolkit.MonomialCongruenceKit

/-!
# Attaining the bound with noninvertible coefficients

Let H = R^(m+n), and take both coefficients equal to two.
Any even modulus above 4 H² gives the sharp bound of 2R.
-/

open Finset GoldbachCircleToolkit.MonomialCongruence

namespace GoldbachCircleToolkit.MonomialCongruenceDemo

theorem sharp {m n R : ℕ} (nm : n ≤ m) (pos : 0 < m+n)
    {e : ℤ} (large : 4*(R^(m+n))^2 < e.natAbs) :
    let H := R^(m+n)
    ∃ T : Finset (ℤ × ℤ),T.card=2*R ∧
      (∀ z ∈ T,admissible e 2 2 n m H z.1 z.2) ∧
      ∀ S : Finset (ℤ × ℤ),(∀ z ∈ S,admissible e 2 2 n m H z.1 z.2) → S.card ≤ T.card := by
  intro H
  have order (l : ℤ) (small : l.natAbs ≤ 2*H^2) (d : e ∣ l*2) : l=0 := by
    by_contra ne
    have h := Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero ne (by decide : (2:ℤ) ≠ 0)))
      (Int.natAbs_dvd_natAbs.mpr d)
    rw [Int.natAbs_mul,show (2:ℤ).natAbs=2 by rfl] at h
    unfold H at small
    omega
  let B := (Icc (-(R:ℤ)) (R:ℤ)).erase 0
  let p (t : ℤ) := (t,t^n)
  have size : (B.image p).card=2*R := by
    have inj : Set.InjOn p ↑B := fun _ _ _ _ h => congrArg Prod.fst h
    have mem : (0:ℤ) ∈ Icc (-(R:ℤ)) (R:ℤ) := mem_Icc.mpr (by omega)
    rw [card_image_of_injOn inj]
    unfold B
    rw [card_erase_of_mem mem,Int.card_Icc]
    omega
  refine ⟨B.image p,size,?_,?_⟩
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨nt,h⟩ := mem_erase.mp ht
    obtain ⟨lo,hi⟩ := mem_Icc.mp h
    refine ⟨nt,pow_ne_zero _ nt,?_,Int.ModEq.refl _⟩
    change t.natAbs^m*(t^n).natAbs ≤ H
    rw [Int.natAbs_pow,←pow_add]
    exact Nat.pow_le_pow_left (by omega : t.natAbs ≤ R) _
  intro S on
  rw [size]
  have root (t : ℕ) (h : t^(m+n) ≤ H) : t ≤ R :=
    (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) pos.ne').mp h
  exact image_count (u:=2) nm order root Prod.mk (fun z hz => ⟨z.1,z.2,on z hz,rfl⟩)


/-- An order threshold linear in the height suffices for a bound of
order R times the number of dyadic intervals. -/
theorem linearOrder {m n H R : ℕ} (nm : n < m) (hp : 0 < H)
    {e f u : ℤ} (order : ∀ l : ℤ,l.natAbs ≤ H → e ∣ l*f → l=0)
    (root : ∀ t : ℕ,t^(m+n) ≤ H → t ≤ R) (S : Finset (ℤ × ℤ))
    (test : ∀ z ∈ S,admissible e f u n m H z.1 z.2) :
    S.card ≤ (Nat.log 2 H+1)*(2*R+20*2^n) := by
  have price := order_bound (u:=u) (I:=S) nm order root Prod.mk
    (fun z hz => ⟨z.1,z.2,test z hz,rfl⟩)
  apply le_of_mul_le_mul_right _ hp
  exact price.trans_eq (by ring)

end GoldbachCircleToolkit.MonomialCongruenceDemo
