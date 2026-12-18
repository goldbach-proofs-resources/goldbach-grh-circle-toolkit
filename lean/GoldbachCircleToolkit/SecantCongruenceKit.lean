import GoldbachCircleToolkit.PolynomialProgressionPreimageKit
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Prod

/-!
# Polynomial differences modulo a composite integer

Let Q have degree d ≥ 2. For n > 0, choose L to be the least positive
integer such that n divides d |lc Q| L^(d−1). Fix h and t modulo n.
Over all pairs z,w with z−w ≡ h and Q(z)−Q(w) ≡ t modulo n,
the difference F(z)−F(w) occupies at most (d−1)^ω(n) residues
modulo L, simultaneously for any choice of integer polynomial F.

The list and its size bound also allow a second pair with a supplied
set of residues. The step L is chosen before the shifts, including
shifts sharing prime divisors with n. For squarefree n coprime to
d |lc Q| one can use L = n.
-/

open Finset Polynomial
open scoped Classical

noncomputable section

namespace GoldbachCircleToolkit.SecantCongruence

variable {Q F : ℤ[X]} {h t s x y z w : ℤ} {S T : Finset ℤ} {n L B : ℕ}

/-- The mixed finite difference is a multiple of the product of
the two steps, even when the steps are not coprime. -/
theorem rectangle_dvd (P : ℤ[X]) (a p r : ℤ) :
    p*r ∣ P.eval a + P.eval (a-r-p) - P.eval (a-p) - P.eval (a-r) := by
  have h := sub_dvd_eval_sub X (X-C p) (P.map (C : ℤ →+* ℤ[X]))
  rw [sub_sub_cancel,eval_map,eval_map,←comp,←comp] at h
  obtain ⟨Q,eq⟩ := h
  have atPoint (x : ℤ) : P.eval x - P.eval (x-p) = p*Q.eval x := by
    simpa only [eval_sub,eval_comp,eval_X,eval_C,eval_mul] using
      congrArg (eval x) eq
  have rd : r ∣ Q.eval a-Q.eval (a-r) := by
    simpa only [sub_sub_cancel] using sub_dvd_eval_sub a (a-r) Q
  rw [show P.eval a + P.eval (a-r-p) - P.eval (a-p) - P.eval (a-r) =
      (P.eval a-P.eval (a-p))-(P.eval (a-r)-P.eval (a-r-p)) by ring,
    atPoint,atPoint,←mul_sub]
  exact mul_dvd_mul_left _ rd

def shift (Q : ℤ[X]) (h t : ℤ) := taylor h Q - Q - C t

theorem top_one (Q : ℤ[X]) (n : ℕ) (deg : Q.natDegree=n+1) (h : ℤ) :
    (taylor h Q).coeff n = (↑(n+1:ℕ):ℤ)*Q.leadingCoeff*h+Q.coeff n := by
  have b : (hasseDeriv n Q).natDegree ≤ 1 :=
    (natDegree_hasseDeriv_le ..).trans (by omega)
  have a : (hasseDeriv n Q).coeff 1 = (↑(n+1:ℕ):ℤ)*Q.leadingCoeff := by
    have k : (n+1).choose n = n+1 := by simp
    rw [hasseDeriv_coeff,add_comm 1 n,k,leadingCoeff,deg]
  have c : (hasseDeriv n Q).coeff 0 = Q.coeff n := by simp [hasseDeriv_coeff]
  rw [taylor_coeff,eq_X_add_C_of_natDegree_le_one b,a,c,eval_add,eval_mul,eval_C,eval_C,eval_X]

theorem shift_coeff (hd : 2 ≤ Q.natDegree) (h t : ℤ) :
    (shift Q h t).coeff (Q.natDegree-1) = (Q.natDegree:ℤ)*Q.leadingCoeff*h := by
  have e : Q.natDegree = (Q.natDegree-1)+1 := by omega
  rw [shift,coeff_sub,coeff_sub,coeff_C,ite_eq_right (by omega),sub_zero,top_one Q _ e h]
  rw [add_sub_cancel_right,←e]

theorem shift_degree (hd : 2 ≤ Q.natDegree) (h t : ℤ) :
    (shift Q h t).natDegree ≤ Q.natDegree-1 := by
  have b : (shift Q h t).natDegree ≤ Q.natDegree := by
    rw [shift,natDegree_sub_C]
    exact (natDegree_sub_le ..).trans (by rw [natDegree_taylor,max_self])
  have z : (shift Q h t).coeff Q.natDegree=0 := by
    rw [shift,coeff_sub,coeff_sub,coeff_C,ite_eq_right (by omega),
      coeff_taylor_natDegree,coeff_natDegree,sub_self,sub_zero]
  rcases eq_or_ne (shift Q h t) 0 with eq|ne
  · rw [eq,natDegree_zero];omega
  have a : (shift Q h t).natDegree ≠ Q.natDegree := by
    intro e
    rw [←e,coeff_natDegree] at z
    exact leadingCoeff_ne_zero.mpr ne z
  omega

theorem leading (hd : 2 ≤ Q.natDegree) (nonzero : h ≠ 0) (t : ℤ) :
    (shift Q h t).natDegree = Q.natDegree-1 ∧
    (shift Q h t).leadingCoeff = (Q.natDegree:ℤ)*Q.leadingCoeff*h := by
  have nz : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by
    intro e;rw [e,natDegree_zero] at hd;omega)
  have good : (Q.natDegree:ℤ) ≠ 0 := by omega
  have deg := le_antisymm (shift_degree hd h t) (le_natDegree_of_ne_zero (by
    rw [shift_coeff hd];exact mul_ne_zero (mul_ne_zero good nz) nonzero))
  exact ⟨deg,by rw [leadingCoeff,deg,shift_coeff hd]⟩

/-- A usable modulus for all secants, fixed before the displacement
and the right hand side of the congruence are chosen. -/
def Spacing (Q : ℤ[X]) (n L : ℕ) : Prop :=
  L ∣ n ∧ ∀ m : ℕ, n ∣ (Q.natDegree*Q.leadingCoeff.natAbs)*m^(Q.natDegree-1) → L ∣ m

theorem exists_spacing (hd : 2 ≤ Q.natDegree) (np : 0 < n) :
    ∃ L,Spacing Q n L ∧ n ∣ (Q.natDegree*Q.leadingCoeff.natAbs)*L^(Q.natDegree-1) := by
  obtain ⟨L,_,a,b,c⟩ := PolynomialProgressionPreimage.common_step
    (Q.natDegree*Q.leadingCoeff.natAbs) n (Q.natDegree-1) np (by omega)
  refine ⟨L,⟨a,fun m h => ?_⟩,b⟩
  rcases Nat.eq_zero_or_pos m with e|p
  · rw [e];exact dvd_zero _
  exact c m p h

theorem squarefree_spacing (hd : 2 ≤ Q.natDegree) (sf : Squarefree n)
    (good : n.Coprime (Q.natDegree*Q.leadingCoeff.natAbs)) : Spacing Q n n := by
  refine ⟨dvd_refl _,fun m dv => ?_⟩
  exact (sf.dvd_pow_iff_dvd (show Q.natDegree-1 ≠ 0 by omega)).mp
    (good.dvd_of_dvd_mul_left dv)

theorem spacing_step (hd : 2 ≤ Q.natDegree) (step : Spacing Q n L)
    (nz : h ≠ 0) (hit : n ∣ (shift Q h t).leadingCoeff.natAbs * B^(shift Q h t).natDegree) :
    (L:ℤ) ∣ h*B := by
  obtain ⟨deg,lc⟩ := leading hd nz t
  rw [deg,lc,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,mul_assoc] at hit
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_natCast]
  apply step.2
  rw [mul_pow]
  exact hit.trans (mul_dvd_mul_left _ (mul_dvd_mul_right
    (dvd_pow_self h.natAbs (show Q.natDegree-1 ≠ 0 by omega)) _))

theorem secant_mod (F : ℤ[X]) (step : (L:ℤ) ∣ h*B)
    (eq : x ≡ y [ZMOD (B:ℤ)]) :
    F.eval (x+h)-F.eval x ≡ F.eval (y+h)-F.eval y [ZMOD (L:ℤ)] := by
  have dv := rectangle_dvd F (y+h) h (y-x)
  rw [show y+h-(y-x)-h=x by ring,add_sub_cancel_right,show y+h-(y-x)=x+h by ring] at dv
  rw [Int.modEq_iff_dvd,show F.eval (y+h)-F.eval y-(F.eval (x+h)-F.eval x) =
    F.eval (y+h)+F.eval x-F.eval y-F.eval (x+h) by ring]
  exact step.trans ((mul_dvd_mul_left _ eq.dvd).trans dv)

def diff (F : ℤ[X]) (h : ℤ) (L : ℕ) (w : ℤ) : ℤ :=
  (F.eval (w+h)-F.eval w) % (L:ℤ)

/-- Restriction to any finite set of solutions with the same exact shift. -/
theorem diff_bound (hd : 2 ≤ Q.natDegree) (np : 0 < n) (step : Spacing Q n L)
    (F : ℤ[X]) (roots : ∀ x ∈ S, Q.eval (x+h)-Q.eval x ≡ t [ZMOD (n:ℤ)]) :
    (S.image (diff F h L)).card ≤ (Q.natDegree-1)^n.primeFactors.card := by
  by_cases z : h=0
  · apply le_trans (b:=1)
    · apply (card_le_card (t:={0}) _).trans (card_singleton _).le
      intro a ha
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      simp [diff,z]
    exact Nat.one_le_pow _ _ (by omega)
  obtain ⟨deg,_⟩ := leading hd z t
  have covers (x : ℤ) (hx : x ∈ S) : (n:ℤ) ∣ (shift Q h t).eval x := by
    rw [shift,eval_sub,eval_sub,taylor_eval,eval_C]
    exact (roots _ hx).symm.dvd
  obtain ⟨B,_,hit,size⟩ := PolynomialRootCover.root_cover (by rw [deg];omega) np covers
  rw [deg] at size
  have div := spacing_step hd step z hit
  apply le_trans _ size
  apply card_le_card_of_surjOn (diff F h L)
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  refine ⟨x % (B:ℤ),mem_image_of_mem _ hx,secant_mod F div ?_⟩
  exact Int.emod_emod ..

theorem eval_mod (Q : ℤ[X]) {a b : ℤ} (same : a ≡ b [ZMOD (n:ℤ)]) :
    Q.eval a ≡ Q.eval b [ZMOD (n:ℤ)] :=
  Int.modEq_iff_dvd.mpr (same.dvd.trans (sub_dvd_eval_sub b a Q))

/-- A list constructed using one full period in the starting variable. -/
def residues (Q F : ℤ[X]) (h t : ℤ) (n L : ℕ) : Finset ℤ :=
  ((Ico (0:ℤ) (n:ℤ)).filter fun j => Q.eval (j+h)-Q.eval j ≡ t [ZMOD (n:ℤ)]).image
    (diff F h L)

theorem residues_card (hd : 2 ≤ Q.natDegree) (np : 0 < n) (step : Spacing Q n L)
    (F : ℤ[X]) (h t : ℤ) :
    (residues Q F h t n L).card ≤ (Q.natDegree-1)^n.primeFactors.card :=
  diff_bound hd np step F (fun _ hj => (mem_filter.mp hj).2)

theorem residues_mem (np : 0 < n) (step : Spacing Q n L) (F : ℤ[X])
    (lin : z-w ≡ h [ZMOD (n:ℤ)]) (pol : Q.eval z-Q.eval w ≡ t [ZMOD (n:ℤ)]) :
    (F.eval z-F.eval w) % (L:ℤ) ∈ residues Q F h t n L := by
  let j := w % (n:ℤ)
  have jp : 0 < (n:ℤ) := by exact_mod_cast np
  have jw : j ≡ w [ZMOD (n:ℤ)] := Int.emod_emod ..
  have jz : j+h ≡ z [ZMOD (n:ℤ)] := by
    simpa only [add_sub_cancel] using (jw.add lin.symm)
  have root := ((eval_mod Q jz).sub (eval_mod Q jw)).trans pol
  have dvd : (L:ℤ) ∣ n := by exact_mod_cast step.1
  exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_Ico.mpr
    ⟨Int.emod_nonneg _ jp.ne',Int.emod_lt_of_pos _ jp⟩,root⟩,
    ((eval_mod F jz).sub (eval_mod F jw)).of_dvd dvd⟩

/-- Three readings from the first pair, modulo n, n and L respectively.
No bound on the number of representations of a reading is needed. -/
def table (Q F : ℤ[X]) (D : Finset (ℤ × ℤ × ℤ)) (s t : ℤ) (n L : ℕ) : Finset ℤ :=
  D.biUnion fun p => (residues Q F (s-p.1) (t-p.2.1) n L).image
    fun u => (p.2.2+u) % (L:ℤ)

theorem table_card (hd : 2 ≤ Q.natDegree) (np : 0 < n) (step : Spacing Q n L)
    (F : ℤ[X]) (D : Finset (ℤ × ℤ × ℤ)) (s t : ℤ) :
    (table Q F D s t n L).card ≤ D.card * (Q.natDegree-1)^n.primeFactors.card := by
  unfold table
  apply card_biUnion_le.trans
  apply le_trans (b:=∑ _ ∈ D,(Q.natDegree-1)^n.primeFactors.card)
  · exact sum_le_sum fun _ _ => card_image_le.trans (residues_card hd np step F _ _)
  rw [sum_const,smul_eq_mul]

theorem remaining {a b u v : ℤ} (p : a ≡ u [ZMOD (n:ℤ)])
    (q : a+b ≡ v [ZMOD (n:ℤ)]) : b ≡ v-u [ZMOD (n:ℤ)] := by
  simpa only [add_sub_cancel_left] using q.sub p

theorem table_mem (np : 0 < n) (step : Spacing Q n L) {D : Finset (ℤ × ℤ × ℤ)}
    {p : ℤ × ℤ × ℤ} (hp : p ∈ D)
    (a : x-y ≡ p.1 [ZMOD (n:ℤ)]) (b : Q.eval x-Q.eval y ≡ p.2.1 [ZMOD (n:ℤ)])
    (c : F.eval x-F.eval y ≡ p.2.2 [ZMOD (L:ℤ)])
    (lin : x-y+(z-w) ≡ s [ZMOD (n:ℤ)])
    (pol : Q.eval x-Q.eval y+(Q.eval z-Q.eval w) ≡ t [ZMOD (n:ℤ)]) :
    (F.eval x-F.eval y+(F.eval z-F.eval w)) % (L:ℤ) ∈ table Q F D s t n L := by
  refine mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨_,residues_mem np step F
    (remaining a lin) (remaining b pol),?_⟩⟩
  exact c.symm.add (show (F.eval z-F.eval w) % (L:ℤ) ≡ F.eval z-F.eval w [ZMOD (L:ℤ)]
    from Int.emod_emod ..)

/-- Distinct data from the two given residue lists. -/
def readings (Q F : ℤ[X]) (S T : Finset ℤ) :=
  (S ×ˢ T).image fun p =>
    (p.1-p.2,Q.eval p.1-Q.eval p.2,F.eval p.1-F.eval p.2)

theorem two_sources (hd : 2 ≤ Q.natDegree) (np : 0 < n) (step : Spacing Q n L)
    (F : ℤ[X]) (S T : Finset ℤ) (s t : ℤ) :
    (table Q F (readings Q F S T) s t n L).card ≤
      S.card*T.card*(Q.natDegree-1)^n.primeFactors.card := by
  apply (table_card hd np step F _ s t).trans
  exact Nat.mul_le_mul_right _ (card_image_le.trans_eq (card_product ..))

theorem two_sources_mem (np : 0 < n) (step : Spacing Q n L) (F : ℤ[X])
    (hx : ∃ a ∈ S,(n:ℤ) ∣ x-a) (hy : ∃ b ∈ T,(n:ℤ) ∣ y-b)
    (lin : x-y+(z-w) ≡ s [ZMOD (n:ℤ)])
    (pol : Q.eval x-Q.eval y+(Q.eval z-Q.eval w) ≡ t [ZMOD (n:ℤ)]) :
    (F.eval x-F.eval y+(F.eval z-F.eval w)) % (L:ℤ) ∈
      table Q F (readings Q F S T) s t n L := by
  obtain ⟨a,ha,dv⟩ := hx
  obtain ⟨b,hb,du⟩ := hy
  have xa := (Int.modEq_iff_dvd.mpr dv).symm
  have yb := (Int.modEq_iff_dvd.mpr du).symm
  have dl : (L:ℤ) ∣ n := by exact_mod_cast step.1
  have key : (a-b,Q.eval a-Q.eval b,F.eval a-F.eval b) ∈ readings Q F S T :=
    mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩
  apply table_mem (Q:=Q) (F:=F) (x:=x) (y:=y) (z:=z) (w:=w) np step key _ _ _ lin pol
  · exact xa.sub yb
  · exact (eval_mod Q xa).sub (eval_mod Q yb)
  exact ((eval_mod F xa).sub (eval_mod F yb)).of_dvd dl

end GoldbachCircleToolkit.SecantCongruence
