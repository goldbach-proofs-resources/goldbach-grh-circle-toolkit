import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive frames with smooth Fermat restrictions

Take the d by r matrix with entries N^(d-i) (j+1)^i, starting at i=j=0.
For fixed d, r and a positive exponent l, every sufficiently large integer
N works simultaneously for all sets of at most d columns. If A is the
matrix of the selected columns, the only complex solution of
Aᵀ ((A x)^l) = 0 is zero. Powers here are taken coordinatewise.

After a change of columns, the selected matrix tends to a coordinate
inclusion. Compactness of the unit sphere makes the nonvanishing
test open. The final lemmas give rank and support consequences.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

noncomputable section

namespace GoldbachCircleToolkit.FermatFrame

open Finset

open Matrix Filter Topology
variable {d m r l : ℕ}

/-- The simultaneous vanishing of all partials of the
restricted diagonal form of degree l+1 is confined to the origin. -/
def grad (l : ℕ) (A : Matrix (Fin d) (Fin m) ℂ) (x : Fin m → ℂ) :=
  Aᵀ *ᵥ fun i => ((A *ᵥ x) i)^l

def Regular (l : ℕ) (A : Matrix (Fin d) (Fin m) ℂ) :=
  ∀ x : Fin m → ℂ,grad l A x=0 → x=0

section MatrixRegularity

variable {A : Matrix (Fin d) (Fin m) ℂ}

theorem grad_scale (t : ℂ) (x : Fin m → ℂ) :
    grad l A (t • x) = t^l • grad l A x := by
  rw [grad,grad,←mulVec_smul]
  simp only [mulVec_smul A]
  congr 1
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow]

theorem Regular.injects (h : Regular l A) (hl : 0 < l)
    (x : Fin m → ℂ) (hx : A *ᵥ x=0) : x=0 := by
  apply h
  rw [grad,hx]
  simp only [Pi.zero_apply,zero_pow hl.ne',Pi.zero_def.symm,mulVec_zero]

theorem Regular.descend (R S : Matrix (Fin m) (Fin m) ℂ)
    (right : R*S=1) (h : Regular l (A*R)) : Regular l A := by
  intro x hx
  have z : S *ᵥ x=0 := by
    apply h
    rw [grad,transpose_mul,←mulVec_mulVec,←mulVec_mulVec,mulVec_mulVec x R S,
      right,one_mulVec]
    change Rᵀ *ᵥ grad l A x=0
    rw [hx,mulVec_zero]
  calc
    x = R *ᵥ (S *ᵥ x) := by rw [mulVec_mulVec,right,one_mulVec]
    _ = 0 := by rw [z,mulVec_zero]

end MatrixRegularity

theorem continuous_grad (l : ℕ) :
    Continuous (fun v : Matrix (Fin d) (Fin m) ℂ × (Fin m → ℂ) => grad l v.1 v.2) := by
  apply continuous_pi
  intro j
  simp only [grad,mulVec,dotProduct,transpose_apply]
  fun_prop

theorem Regular.of_sphere {A : Matrix (Fin d) (Fin m) ℂ}
    (h : ∀ x ∈ Metric.sphere (0 : Fin m → ℂ) 1,grad l A x ≠ 0) : Regular l A := by
  intro x hx
  by_contra nz
  let t := (↑‖x‖ : ℂ)⁻¹
  have hp : t • x ∈ Metric.sphere (0 : Fin m → ℂ) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul]
    simp only [t,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)
  exact h _ hp (by rw [grad_scale,hx,smul_zero])

theorem sphere_near {X E V : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [ProperSpace E] [TopologicalSpace V] [T2Space V] [Zero V]
    {F : X × E → V} (hc : Continuous F) {a : X}
    (hn : ∀ x,F (a,x)=0 → x=0) :
    ∃ U : Set X,(∀ b ∈ U,∀ x ∈ Metric.sphere (0:E) 1,F (b,x) ≠ 0) ∧ IsOpen U ∧ a ∈ U := by
  let O := {v | F v ≠ 0}
  have ho : IsOpen O := isOpen_ne_fun hc continuous_const
  have inc : ({a} : Set X) ×ˢ Metric.sphere (0:E) 1 ⊆ O := by
    rintro ⟨b,x⟩ ⟨hb,hx⟩
    change b=a at hb
    subst b
    change F (a,x) ≠ 0
    intro z
    change x ∈ Metric.sphere (0:E) 1 at hx
    rw [Metric.mem_sphere,hn x z,dist_self] at hx
    exact zero_ne_one hx
  obtain ⟨U,V,uo,_,ua,vs,ok⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) ho inc
  exact ⟨U,fun b hb x hx => ok (show (b,x) ∈ U ×ˢ V from ⟨hb,vs hx⟩),
    uo,ua (Set.mem_singleton _)⟩

theorem regular_open (l : ℕ) :
    IsOpen {A : Matrix (Fin d) (Fin m) ℂ | Regular l A} := by
  rw [isOpen_iff_forall_mem_open]
  intro A hA
  obtain ⟨U,ne,op,mem⟩ := sphere_near (continuous_grad (d:=d) (m:=m) l) (a:=A) hA
  exact ⟨U,fun B hb => Regular.of_sphere (ne B hb),op,mem⟩

def first (h : m ≤ d) : Matrix (Fin d) (Fin m) ℂ :=
  Matrix.of fun i j => if i=Fin.castLE h j then 1 else 0

theorem first_mul (h : m ≤ d) (x : Fin m → ℂ) (j : Fin m) :
    (first h *ᵥ x) (Fin.castLE h j)=x j := by
  simp [mulVec,dotProduct,first]

theorem first_transpose_mul (h : m ≤ d) (y : Fin d → ℂ) (j : Fin m) :
    ((first h)ᵀ *ᵥ y) j=y (Fin.castLE h j) := by
  simp [mulVec,dotProduct,first]

theorem first_regular (h : m ≤ d) : Regular l (first h) := by
  intro x hx
  funext j
  have eq := congrFun hx j
  rw [grad,first_transpose_mul,first_mul,Pi.zero_apply] at eq
  exact eq_zero_of_pow_eq_zero eq

def tall (d : ℕ) (v : Fin m → ℂ) : Matrix (Fin d) (Fin m) ℂ :=
  Matrix.of fun i j => v j^i.val

def topBlock (v : Fin m → ℂ) := (vandermonde v)ᵀ

theorem top_unit {v : Fin m → ℂ} (hv : Function.Injective v) :
    IsUnit (topBlock v).det := by
  rw [topBlock,det_transpose,isUnit_iff_ne_zero,det_vandermonde_ne_zero_iff]
  exact hv

def reduce (d : ℕ) (v : Fin m → ℂ) := tall d v * (topBlock v)⁻¹

theorem reduce_top {v : Fin m → ℂ} (hv : Function.Injective v)
    (i : Fin d) (hi : i.val < m) (j : Fin m) :
    reduce d v i j=if i.val=j.val then 1 else 0 := by
  have eq := congrArg (fun A : Matrix (Fin m) (Fin m) ℂ => A ⟨i.val,hi⟩ j)
    (Matrix.mul_nonsing_inv (topBlock v) (top_unit hv))
  change (topBlock v * (topBlock v)⁻¹) ⟨i.val,hi⟩ j =
    (1 : Matrix (Fin m) (Fin m) ℂ) ⟨i.val,hi⟩ j at eq
  rw [Matrix.mul_apply,Matrix.one_apply] at eq
  simp only [Fin.ext_iff] at eq
  rw [reduce,Matrix.mul_apply]
  exact eq

def limitFrame (d : ℕ) (v : Fin m → ℂ) (t : ℂ) : Matrix (Fin d) (Fin m) ℂ :=
  Matrix.of fun i j => t^(i.val-j.val) * reduce d v i j

theorem continuous_frame (d : ℕ) (v : Fin m → ℂ) : Continuous (limitFrame d v) := by
  apply continuous_matrix
  intro i j
  simp only [limitFrame,Matrix.of_apply]
  fun_prop

theorem at_zero {v : Fin m → ℂ} (hv : Function.Injective v) (h : m ≤ d) :
    limitFrame d v 0=first h := by
  ext i j
  rw [limitFrame,Matrix.of_apply,first,Matrix.of_apply]
  simp only [Fin.ext_iff,Fin.val_castLE]
  by_cases hi : i.val < m
  · rw [reduce_top hv i hi]
    by_cases eq : i.val=j.val
    · rw [eq,tsub_self,pow_zero,one_mul]
    rw [ite_eq_right eq,mul_zero]
  have lt : j.val < i.val := lt_of_lt_of_le j.isLt (le_of_not_gt hi)
  rw [zero_pow (Nat.sub_pos_of_lt lt).ne',zero_mul,ite_eq_right lt.ne']

theorem eventually_regular {v : Fin m → ℂ} (hv : Function.Injective v) (h : m ≤ d)
    (l : ℕ) : ∀ᶠ t in 𝓝 (0:ℂ),Regular l (limitFrame d v t) := by
  have good : Regular l (limitFrame d v 0) := by rw [at_zero hv h];exact first_regular h
  exact (continuous_frame d v).continuousAt ((regular_open l).mem_nhds good)

def scaleRows (d : ℕ) (v : Fin m → ℂ) (N : ℂ) :=
  diagonal (fun i : Fin d => N^(d-i.val)) * tall d v

def changeCols (d : ℕ) (v : Fin m → ℂ) (N : ℂ) :=
  (topBlock v)⁻¹ * diagonal (fun j : Fin m => (N^(d-j.val))⁻¹)

theorem change_right {v : Fin m → ℂ} (hv : Function.Injective v)
    (d : ℕ) {N : ℂ} (hn : N ≠ 0) :
    ∃ S,changeCols d v N * S=1 := by
  refine ⟨diagonal (fun j : Fin m => N^(d-j.val)) * topBlock v,?_⟩
  rw [changeCols,Matrix.mul_assoc,←Matrix.mul_assoc (diagonal (fun j : Fin m => (N^(d-j.val))⁻¹)),diagonal_mul_diagonal]
  simp only [inv_mul_cancel₀ (pow_ne_zero _ hn),diagonal_one,one_mul]
  exact nonsing_inv_mul _ (top_unit hv)

theorem scale_normal {v : Fin m → ℂ} (hv : Function.Injective v)
    {N : ℂ} (hn : N ≠ 0) :
    scaleRows d v N * changeCols d v N = limitFrame d v N⁻¹ := by
  rw [scaleRows,changeCols,Matrix.mul_assoc,←Matrix.mul_assoc (tall d v)]
  change diagonal _ * (reduce d v * diagonal _) = _
  ext i j
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,limitFrame,Matrix.of_apply]
  rcases le_or_gt j.val i.val with le|lt
  · have add : d-j.val=(d-i.val)+(i.val-j.val) := by omega
    rw [add,pow_add,mul_inv,inv_pow]
    have nz := pow_ne_zero (d-i.val) hn
    calc
      _ = (N^(d-i.val)*(N^(d-i.val))⁻¹) * (N^(i.val-j.val))⁻¹ * reduce d v i j := by ring
      _ = _ := by rw [mul_inv_cancel₀ nz,one_mul]
  rw [reduce_top hv i (lt.trans j.isLt),ite_eq_right lt.ne,zero_mul,mul_zero,mul_zero]

theorem reciprocal_nat :
    Tendsto (fun n : ℕ => (n:ℂ)⁻¹) atTop (𝓝 0) := by
  have lim : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_zero]
    using (Complex.continuous_ofReal.tendsto 0).comp lim

theorem scaled_regular {v : Fin m → ℂ} (hv : Function.Injective v) (h : m ≤ d)
    (l : ℕ) : ∀ᶠ N : ℕ in atTop,Regular l (scaleRows d v N) := by
  filter_upwards [reciprocal_nat.eventually (eventually_regular hv h l),eventually_gt_atTop 0]
    with N ok pos
  have nz : (N:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  obtain ⟨S,inv⟩ := change_right hv d nz
  apply Regular.descend _ S inv
  rw [scale_normal hv nz]
  exact ok

def select (A : Fin d → Fin r → ℤ) (f : Fin m ↪ Fin r) :
    Matrix (Fin d) (Fin m) ℂ := Matrix.of fun i j => (A i (f j) : ℂ)

def Good (l : ℕ) (A : Fin d → Fin r → ℤ) : Prop :=
  ∀ m : ℕ,m ≤ d → ∀ f : Fin m ↪ Fin r,Regular l (select A f)

def entries (d r N : ℕ) (i : Fin d) (j : Fin r) : ℤ :=
  (N:ℤ)^(d-i.val) * ((j.val:ℤ)+1)^i.val

def nodes (f : Fin m ↪ Fin r) (j : Fin m) : ℂ := ((f j).val:ℂ)+1

theorem nodes_inj (f : Fin m ↪ Fin r) : Function.Injective (nodes f) := by
  intro x y h
  apply f.injective
  apply Fin.ext
  exact Nat.cast_injective (R:=ℂ) (add_right_cancel h : ((f x).val:ℂ)=(f y).val)

theorem select_eq (d N : ℕ) (f : Fin m ↪ Fin r) :
    select (entries d r N) f=scaleRows d (nodes f) N := by
  ext i j
  rw [select,Matrix.of_apply,scaleRows,Matrix.diagonal_mul,tall,Matrix.of_apply]
  simp [entries,nodes]

/-- One integer scale works simultaneously for every selection of at most d columns. -/
theorem good_entries (d r l : ℕ) : ∀ᶠ N : ℕ in atTop,Good l (entries d r N) := by
  have all : ∀ᶠ N : ℕ in atTop,∀ j : Fin (d+1),∀ f : Fin j.val ↪ Fin r,
      Regular l (select (entries d r N) f) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun f => ?_
    simp only [select_eq]
    exact scaled_regular (nodes_inj f) (Nat.le_of_lt_succ j.isLt) l
  filter_upwards [all] with N ok
  exact fun m h f => ok ⟨m,Nat.lt_succ_of_le h⟩ f

theorem exists_positive (d r l : ℕ) :
    ∃ A : Fin d → Fin r → ℤ,Good l A ∧ ∀ i j,0 < A i j := by
  obtain ⟨N,h,hn⟩ := ((good_entries d r l).and (eventually_gt_atTop 0)).exists
  refine ⟨entries d r N,h,fun i j => ?_⟩
  unfold entries
  positivity

variable {A : Fin d → Fin r → ℤ} {x : Fin r → ℂ} {y : Fin d → ℂ}

def value (A : Fin d → Fin r → ℤ) (x : Fin r → ℂ) (i : Fin d) :=
  ∑ j,(A i j : ℂ)*x j

def dual (A : Fin d → Fin r → ℤ) (y : Fin d → ℂ) (j : Fin r) :=
  ∑ i,(A i j : ℂ)*y i

theorem Good.full_rank (h : Good l A) (hl : 0 < l)
    (f : Fin d ↪ Fin r) : IsUnit (select A f) := by
  rw [←mulVec_injective_iff_isUnit]
  intro x y eq
  have z : x-y=0 := (h d le_rfl f).injects hl _ (by rw [mulVec_sub,eq,sub_self])
  exact sub_eq_zero.mp z

theorem Good.dual_zero (h : Good l A) (hl : 0 < l) (s : Finset (Fin r)) (hs : d ≤ s.card)
    (van : ∀ j ∈ s,dual A y j=0) : y=0 := by
  let f := (Fin.castLEEmb hs).trans (s.orderEmbOfFin rfl).toEmbedding
  have u : IsUnit (select A f)ᵀ := by
    rw [isUnit_iff_isUnit_det,det_transpose]
    exact (isUnit_iff_isUnit_det _).mp (h.full_rank hl f)
  apply Matrix.mulVec_injective_of_isUnit u
  rw [mulVec_zero]
  exact funext fun j => van (f j) (s.orderEmbOfFin_mem rfl _)

theorem value_select (A : Fin d → Fin r → ℤ) (x : Fin r → ℂ)
    (s : Finset (Fin r)) (cover : ∀ j,x j ≠ 0 → j ∈ s) :
    let f := (s.orderEmbOfFin rfl).toEmbedding
    select A f *ᵥ (fun j => x (f j))=value A x := by
  intro f
  funext i
  have eq : univ.image f=s := s.image_orderEmbOfFin_univ rfl
  have sub : univ.image f ⊆ (univ : Finset (Fin r)) := subset_univ _
  have off (j) (_ : j ∈ (univ : Finset (Fin r))) (hj : j ∉ univ.image f) :
      (A i j : ℂ)*x j=0 := by
    rw [eq] at hj
    rw [not_not.mp (mt (cover j) hj),mul_zero]
  rw [value,←sum_subset sub off,sum_image f.injective.injOn]
  rfl

theorem Good.small (h : Good l A) (s : Finset (Fin r)) (hs : s.card ≤ d)
    (cover : ∀ j,x j ≠ 0 → j ∈ s)
    (crit : ∀ j ∈ s,dual A (fun i => (value A x i)^l) j=0) : x=0 := by
  let f := (s.orderEmbOfFin rfl).toEmbedding
  have hz : (fun j => x (f j))=0 := by
    apply h _ hs f
    rw [grad,show select A f *ᵥ (fun j => x (f j))=value A x from value_select A x s cover]
    exact funext fun j => crit _ (s.orderEmbOfFin_mem rfl j)
  funext j
  by_contra ne
  have hj : j ∈ s := cover j ne
  rw [←show univ.image f=s from s.image_orderEmbOfFin_univ rfl] at hj
  obtain ⟨k,_,rfl⟩ := mem_image.mp hj
  exact ne (congrFun hz k)

def active (x : Fin r → ℂ) := univ.filter fun j => x j ≠ 0

theorem active_iff (j : Fin r) : j ∈ active x ↔ x j ≠ 0 := by simp [active]

theorem Good.stationary (h : Good l A) (hl : 0 < l) (hx : x ≠ 0)
    (crit : ∀ j,x j ≠ 0 → dual A (fun i => (value A x i)^l) j=0) :
    d < (active x).card ∧ value A x=0 := by
  have big : d < (active x).card := by
    by_contra! le
    exact hx (h.small _ le (fun _ => (active_iff _).mpr)
      fun j hj => crit j ((active_iff _).mp hj))
  have eq := h.dual_zero hl _ big.le (fun j hj => crit j ((active_iff _).mp hj))
  exact ⟨big,funext fun i => eq_zero_of_pow_eq_zero (congrFun eq i)⟩

variable {u : Fin r → ℂ} {e : ℕ}

def powerImage (A : Fin d → Fin r → ℤ) (e : ℕ) (u : Fin r → ℂ) :=
  value A (fun j => (u j)^e)

def pull (A : Fin d → Fin r → ℤ) (e : ℕ) (u : Fin r → ℂ) (y : Fin d → ℂ)
    (j : Fin r) := (e:ℂ)*(u j)^(e-1)*dual A y j

theorem pull_zero (he : 0 < e) {j : Fin r} (hj : u j ≠ 0)
    (h : pull A e u y j = 0) : dual A y j=0 := by
  have p : (e:ℂ) ≠ 0 := by exact_mod_cast he.ne'
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero p (pow_ne_zero _ hj))

/-- At any nonzero stationary vector of the power substitution,
the image is zero and every single-column deletion leaves full rank. -/
theorem Good.power_stationary (h : Good l A) (hl : 0 < l) (he : 0 < e) (hu : u ≠ 0)
    (crit : pull A e u (fun i => (powerImage A e u i)^l)=0) :
    powerImage A e u=0 ∧ d < (active u).card ∧
      ∀ a : Fin r,∀ z : Fin d → ℂ,(∀ j,j ≠ a → pull A e u z j=0) → z=0 := by
  have nx : (fun j => u j^e) ≠ 0 :=
    fun h => hu (funext fun j => eq_zero_of_pow_eq_zero (congrFun h j))
  have eq : active (fun j => u j^e)=active u := by
    ext j
    simp only [active_iff]
    exact ⟨fun nz z => nz (by rw [z,zero_pow he.ne']),fun nz => pow_ne_zero e nz⟩
  obtain ⟨big,zero⟩ := h.stationary hl nx
    (fun j hj => pull_zero he (fun z => hj (by rw [z,zero_pow he.ne'])) (congrFun crit j))
  rw [eq] at big
  refine ⟨zero,big,fun a z vanish => h.dual_zero hl ((active u).erase a) ?_ ?_⟩
  · by_cases ha : a ∈ active u
    · rw [card_erase_of_mem ha]
      omega
    rw [erase_eq_of_notMem ha]
    exact big.le
  intro j hj
  obtain ⟨ne,mem⟩ := mem_erase.mp hj
  exact pull_zero he ((active_iff j).mp mem) (vanish j ne)

end GoldbachCircleToolkit.FermatFrame
