/-
ZanyDReam with OpenAI Codex. Apache-2.0.
-/

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Projection

/-!
# Equivariant parity splitting for a bounded graded complex

On the chosen subspaces let `d` raise degree, `b` lower degree and `D = d + b`.
The Cartan identity makes `D²` act by the coefficient endomorphism `C`.
If its kernel complements its range and positive degrees take values in that
range, only degree zero contributes a kernel. The explicit splitting keeps
that kernel coordinate alongside the odd vector `D x`.

Use `bijOn_split` for bijectivity and `split_act` for naturality. The latter
works separately for each symmetry and needs no finiteness assumption.
-/

namespace GoldbachCircleToolkit.EquivariantParity

noncomputable section

variable {ι : ℕ → Type*} {n r : ℕ} {E W : Type*} [Field E] [AddCommGroup W] [Module E W]

/-- Coefficient functions in a single degree. -/
abbrev Eval (ι : ℕ → Type*) (r : ℕ) (W : Type*) := ι r → W

/-- A tuple in degrees zero through `n - 1`. -/
abbrev Total (ι : ℕ → Type*) (n : ℕ) (W : Type*) := (i : Fin n) → Eval ι i.val W

/-- Reindex in degree `r` and apply a coefficient endomorphism. -/
def act (σ : ∀ r, ι r → ι r) (u : Module.End E W) (x : Eval ι r W) : Eval ι r W :=
  fun f => u (x (σ r f))

private def atDeg (x : Total ι n W) (r : ℕ) : Eval ι r W :=
  if h : r < n then x ⟨r,h⟩ else 0

private theorem at_lt (x : Total ι n W) (hr : r < n) : atDeg x r = x ⟨r, hr⟩ :=
  dite_eq_left hr

private theorem at_ge (x : Total ι n W) (hr : n ≤ r) : atDeg x r = 0 :=
  dite_eq_right (not_lt.mpr hr)

/-- Truncated degree-wise constraints with support in parity `p` (0 or 1). -/
def piece (n : ℕ) (K : ∀ i, Submodule E (Eval ι i W)) (p : ℕ) : Submodule E (Total ι n W) := {
  carrier := {x | ∀ i : Fin n, x i ∈ K i.val ∧ (i.val % 2 ≠ p → x i = 0)}
  zero_mem' := fun i => ⟨(K i.val).zero_mem, fun _ => rfl⟩, add_mem' := by
    intro x y hx hy i
    exact ⟨(K _).add_mem (hx i).1 (hy i).1, fun h => by simp [(hx i).2 h, (hy i).2 h]⟩
  smul_mem' := by
    intro c x hx i
    exact ⟨(K _).smul_mem _ (hx i).1, fun h => by simp [(hx i).2 h]⟩
}

variable {K : ∀ i, Submodule E (Eval ι i W)} {p : ℕ} {x : Total ι n W}

private theorem at_mem (hx : x ∈ piece n K p) (r : ℕ) : atDeg x r ∈ K r := by
  by_cases h : r < n
  · rw [at_lt _ h]; exact (hx ⟨r,h⟩).1
  rw [at_ge _ (not_lt.mp h)]; exact (K _).zero_mem

private theorem at_neq (hx : x ∈ piece n K p) (h : r % 2 ≠ p) : atDeg x r = 0 := by
  by_cases hr : r < n
  · rw [at_lt _ hr]; exact (hx _).2 h
  exact at_ge _ (not_lt.mp hr)

variable (d : ∀ r, Eval ι r W →ₗ[E] Eval ι (r + 1) W)
    (b : ∀ r, Eval ι (r + 1) W →ₗ[E] Eval ι r W)

private def opAt (x : Total ι n W) : ∀ r, Eval ι r W
  | 0 => b 0 (atDeg x 1)
  | r + 1 => b (r + 1) (atDeg x (r + 2)) + d r (atDeg x r)

private def op (n : ℕ) : Module.End E (Total ι n W) where
  toFun x i := opAt d b x i.val
  map_add' x y := by
    have add (r : ℕ) : atDeg (x + y) r = atDeg x r + atDeg y r := by
      unfold atDeg; split <;> simp
    funext ⟨r, hr⟩
    change opAt d b (x + y) r = opAt d b x r + opAt d b y r
    cases r <;> simp only [opAt, add, map_add]
    exact add_add_add_comm ..
  map_smul' c x := by
    have sm (r : ℕ) : atDeg (c • x) r = c • atDeg x r := by
      unfold atDeg; split <;> simp
    funext ⟨r, hr⟩
    change opAt d b (c • x) r = c • opAt d b x r
    cases r <;> simp only [opAt, sm, map_smul, smul_add]

variable (hd : ∀ r, ∀ x ∈ K r, d r x ∈ K (r + 1))
    (hb : ∀ r, ∀ x ∈ K (r + 1), b r x ∈ K r)

section
include hd hb

private theorem opAt_mem (hx : x ∈ piece n K p) (r : ℕ) : opAt d b x r ∈ K r := by
  cases r with
  | zero => exact hb _ _ (at_mem hx _)
  | succ r => exact (K _).add_mem (hb _ _ (at_mem hx _)) (hd _ _ (at_mem hx _))

private theorem op_mem (hx : x ∈ piece n K p) : op d b n x ∈ piece n K (1 - p) := by
  rintro ⟨r, hr⟩
  refine ⟨opAt_mem d b hd hb hx r, ?_⟩
  change r % 2 ≠ 1 - p → opAt d b x r = 0
  intro h
  cases r with
  | zero => rw [opAt, at_neq hx (show 1 % 2 ≠ p by omega), map_zero]
  | succ r =>
    rw [opAt, at_neq hx (show (r + 2) % 2 ≠ p by omega),
      at_neq hx (show r % 2 ≠ p by omega), map_zero, map_zero, zero_add]

private theorem op_at (hkn : K n = ⊥) (hx : x ∈ piece n K p) (hr : r ≤ n) :
    atDeg (op d b n x) r = opAt d b x r := by
  rcases hr.eq_or_lt with rfl | lt
  · have h := opAt_mem d b hd hb hx r
    rw [hkn, Submodule.mem_bot] at h
    rw [at_ge _ le_rfl, h]
  rw [at_lt _ lt]
  rfl

private theorem op_op (hkn : K n = ⊥) (C : Module.End E W)
    (hd2 : ∀ r, ∀ x ∈ K r, d (r + 1) (d r x) = 0)
    (hb2 : ∀ r, ∀ x ∈ K (r + 2), b r (b (r + 1) x) = 0)
    (h0 : ∀ x ∈ K 0, b 0 (d 0 x) = C ∘ x)
    (h1 : ∀ r, ∀ x ∈ K (r + 1), b (r + 1) (d (r + 1) x) + d r (b r x) = C ∘ x)
    (hx : x ∈ piece n K p) (i : Fin n) : op d b n (op d b n x) i = C ∘ x i := by
  have up (r : ℕ) (hr : r < n) :
      b r (atDeg (op d b n x) (r + 1)) = b r (d r (x ⟨r, hr⟩)) := by
    rw [op_at d b hd hb hkn hx hr, opAt, map_add, hb2 _ _ (at_mem hx _), zero_add,
      at_lt _ hr]
  rcases i with ⟨r, hr⟩
  change opAt d b (op d b n x) r = C ∘ x ⟨r, hr⟩
  cases r with
  | zero =>
    rw [opAt, up _ hr, h0 _ (hx ⟨0,hr⟩).1]
  | succ r =>
    have down : d r (atDeg (op d b n x) r) = d r (b r (x ⟨r + 1, hr⟩)) := by
      rw [op_at d b hd hb hkn hx (show r ≤ n by omega)]
      cases r with
      | zero => rw [opAt, at_lt _ hr]
      | succ t =>
        rw [opAt, map_add, hd2 _ _ (at_mem hx _), add_zero, at_lt _ hr]
    rw [opAt, up _ hr, down, h1 _ _ (hx ⟨r + 1, hr⟩).1]

end

private theorem op_action (σ : ∀ r, ι r → ι r) (u : Module.End E W)
    (hdg : ∀ r, ∀ x ∈ K r, d r (act σ u x) = act σ u (d r x))
    (hbg : ∀ r, ∀ x ∈ K (r + 1), b r (act σ u x) = act σ u (b r x))
    (hx : x ∈ piece n K p) (i : Fin n) :
    op d b n (fun j => act σ u (x j)) i = act σ u (op d b n x i) := by
  have at_act (r : ℕ) : atDeg (fun j => act σ u (x j)) r = act σ u (atDeg x r) := by
    unfold atDeg; split
    · rfl
    funext f; simp [act]
  rcases i with ⟨r, hr⟩
  change opAt d b (fun j => act σ u (x j)) r = act σ u (opAt d b x r)
  cases r with
  | zero => rw [opAt, opAt, at_act, hbg _ _ (at_mem hx _)]
  | succ r =>
    rw [opAt, opAt, at_act, at_act, hbg _ _ (at_mem hx _), hdg _ _ (at_mem hx _)]
    funext f; simp [act]

private theorem proj_comm {C u : Module.End E W} (hc : IsCompl C.ker C.range)
    (h : Commute u C) (w : W) :
    C.ker.projection C.range hc (u w) = u (C.ker.projection C.range hc w) := by
  let P := C.ker.projection C.range hc
  have eq (v : W) : u (C v) = C (u v) := DFunLike.congr_fun h.eq v
  have hleft : u (P w) ∈ C.ker := by
    have hp : C (P w) = 0 := Submodule.projection_apply_mem hc w
    rw [LinearMap.mem_ker, ← eq, hp, map_zero]
  have hright : u (w - P w) ∈ C.range := by
    obtain ⟨v, hv⟩ := Submodule.sub_projection_mem hc w
    exact ⟨u v, (eq v).symm.trans (congrArg u hv)⟩
  rw [map_sub] at hright
  have hz := (Submodule.projection_apply_eq_zero_iff hc).mpr hright
  rw [map_sub, Submodule.projection_apply_of_mem_left hc hleft, sub_eq_zero] at hz
  exact hz

private def harmonic (hn : 1 ≤ n) (o : ι 0)
    (C : Module.End E W) (hc : IsCompl C.ker C.range) : Total ι n W →ₗ[E] W :=
  let P := C.ker.projection C.range hc
  { toFun := fun x => P (x ⟨0, hn⟩ o)
    map_add' := fun _ _ => map_add P _ _
    map_smul' := fun _ _ => map_smul P _ _ }

/-- The first coordinate projects the degree-zero value onto the kernel along
the range. The second adds the raising and lowering maps on the truncated tuple. -/
def splitMap (hn : 1 ≤ n) (o : ι 0)
    (d : ∀ r, Eval ι r W →ₗ[E] Eval ι (r + 1) W)
    (b : ∀ r, Eval ι (r + 1) W →ₗ[E] Eval ι r W)
    (C : Module.End E W) (hc : IsCompl C.ker C.range) :
    Total ι n W →ₗ[E] W × Total ι n W :=
  (harmonic hn o C hc).prod (op d b n)

/-- Every compatible symmetry intertwines the same splitting. The reindexing
can be any family of maps fixing the chosen degree-zero coordinate. Stability
of `K` under the symmetry is unnecessary for this ambient identity. -/
theorem split_act (hn : 1 ≤ n) (o : ι 0)
    (C : Module.End E W) (hc : IsCompl C.ker C.range)
    (σ : ∀ r, ι r → ι r) (u : Module.End E W) (ho : σ 0 o = o) (hu : Commute u C)
    (hdg : ∀ r, ∀ x ∈ K r, d r (act σ u x) = act σ u (d r x))
    (hbg : ∀ r, ∀ x ∈ K (r + 1), b r (act σ u x) = act σ u (b r x))
    (hx : x ∈ piece n K 0) :
    splitMap hn o d b C hc (fun j => act σ u (x j)) =
      (u (splitMap hn o d b C hc x).1, fun j => act σ u ((splitMap hn o d b C hc x).2 j)) := by
  refine Prod.ext ?_ (funext (op_action d b σ u hdg hbg hx))
  let P := C.ker.projection C.range hc
  change P (u (x ⟨0, hn⟩ (σ 0 o))) = u (P (x ⟨0, hn⟩ o))
  rw [ho]
  exact proj_comm hc hu _

/-- The splitting restricts to a bijection from the even part onto
`ker C × odd`. Degree zero has one coordinate. Positive degrees land in
`range C`, and the cutoff `K n = ⊥` prevents a boundary term. Only the odd
part needs finite dimension. No characteristic or symmetry condition is used. -/
theorem bijOn_split (hn : 1 ≤ n) [Subsingleton (ι 0)] (o : ι 0)
    (K : ∀ r, Submodule E (Eval ι r W)) [FiniteDimensional E (piece n K 1)]
    (d : ∀ r, Eval ι r W →ₗ[E] Eval ι (r + 1) W)
    (b : ∀ r, Eval ι (r + 1) W →ₗ[E] Eval ι r W)
    (C : Module.End E W) (hc : IsCompl C.ker C.range)
    (hk0 : K 0 = ⊤) (hkn : K n = ⊥)
    (hkr : ∀ r, ∀ x ∈ K (r + 1), ∀ f, x f ∈ C.range)
    (hd : ∀ r, ∀ x ∈ K r, d r x ∈ K (r + 1))
    (hb : ∀ r, ∀ x ∈ K (r + 1), b r x ∈ K r)
    (hd2 : ∀ r, ∀ x ∈ K r, d (r + 1) (d r x) = 0)
    (hb2 : ∀ r, ∀ x ∈ K (r + 2), b r (b (r + 1) x) = 0)
    (h0 : ∀ x ∈ K 0, b 0 (d 0 x) = C ∘ x)
    (h1 : ∀ r, ∀ x ∈ K (r + 1), b (r + 1) (d (r + 1) x) + d r (b r x) = C ∘ x) :
    Set.BijOn (splitMap hn o d b C hc) (piece n K 0 : Set (Total ι n W))
      (Set.prod (C.ker : Set W) (piece n K 1 : Set (Total ι n W))) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let F := harmonic (ι := ι) hn o C hc
  let D := op d b n
  have hF (x : Total ι n W) : F x ∈ C.ker := Submodule.projection_apply_mem hc _
  have hde (x) (hx : x ∈ piece n K 0) : D x ∈ piece n K 1 := op_mem d b hd hb hx
  have hdo (x) (hx : x ∈ piece n K 1) : D x ∈ piece n K 0 := op_mem d b hd hb hx
  have sq {p} {x} (hx : x ∈ piece n K p) (i : Fin n) (f : ι i.val) :
      D (D x) i f = C (x i f) := congrFun (op_op d b hd hb hkn C hd2 hb2 h0 h1 hx i) f
  -- A vector killed by D² is supported in degree zero.
  have zero {p} {x} (hx : x ∈ piece n K p) (hz : D (D x) = 0)
      (hz₀ : x i₀ = 0) : x = 0 := by
    funext ⟨r, hr⟩
    cases r with
    | zero => exact hz₀
    | succ r =>
      funext f
      apply Submodule.disjoint_def.mp hc.disjoint _ _ (hkr r _ (hx ⟨r + 1, hr⟩).1 f)
      rw [LinearMap.mem_ker, ← sq hx ⟨r + 1, hr⟩, hz]
      rfl
  have odd (x) (hx : x ∈ piece n K 1) (hz : D (D x) = 0) : x = 0 :=
    zero hx hz ((hx i₀).2 (show 0 % 2 ≠ 1 by decide))
  -- On the odd part, injectivity of D² gives all the required preimages.
  have hs (x) (hx : x ∈ piece n K 1) : (D.comp D) x ∈ piece n K 1 := hde _ (hdo _ hx)
  have hi : Function.Injective ((D.comp D).restrict hs) :=
    (LinearMap.injective_restrict_iff hs).mpr
      (Submodule.disjoint_def.mpr (fun x hx hz => odd x hx hz))
  change Set.BijOn (F.prod D) _ _
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact ⟨hF x, hde x hx⟩
  · intro x hx y hy h
    have ha : F (x - y) = 0 := by rw [map_sub, sub_eq_zero]; exact congrArg Prod.fst h
    have hz : D (x - y) = 0 := by rw [map_sub, sub_eq_zero]; exact congrArg Prod.snd h
    have hz' : D (D (x - y)) = 0 := by rw [hz, map_zero]
    have hm := (piece n K 0).sub_mem hx hy
    apply sub_eq_zero.mp
    apply zero hm hz'
    funext f
    have hf : f = o := Subsingleton.elim _ _
    subst f
    have hk : (x - y) i₀ o ∈ C.ker := by
      rw [LinearMap.mem_ker, ← sq hm i₀, hz']
      rfl
    exact (Submodule.projection_apply_of_mem_left hc hk).symm.trans ha
  · rintro ⟨w, y⟩ ⟨hw, hy⟩
    obtain ⟨⟨z, hz⟩, hz'⟩ := LinearMap.surjective_of_injective hi ⟨y, hy⟩
    have hzz : D (D z) = y := congrArg Subtype.val hz'
    -- Correct the kernel coordinate of D z without changing its odd image.
    let t := w - F (D z)
    have ht : t ∈ C.ker := C.ker.sub_mem hw (hF _)
    let e : Total ι n W := fun i _ => if i.val = 0 then t else 0
    have hem : e ∈ piece n K 0 := by
      rintro ⟨r, hr⟩
      cases r with
      | zero =>
        refine ⟨?_, fun h => False.elim (h rfl)⟩
        change e i₀ ∈ K 0
        rw [hk0]; exact Submodule.mem_top
      | succ r =>
        have he : e ⟨r + 1, hr⟩ = 0 := by funext f; simp [e]
        exact ⟨he ▸ (K _).zero_mem, fun _ => he⟩
    have hez : D (D e) = 0 := by
      funext i f
      rw [sq hem]
      change C (if i.val = 0 then t else 0) = 0
      split
      · exact ht
      · exact map_zero _
    have he : D e = 0 := odd _ (hde e hem) (by rw [hez, map_zero])
    have hfe : F e = t := Submodule.projection_apply_of_mem_left hc ht
    refine ⟨e + D z, (piece n K 0).add_mem hem (hdo z hz), Prod.ext ?_ ?_⟩
    · change F (e + D z) = w
      rw [map_add, hfe]
      exact sub_add_cancel _ _
    · change D (e + D z) = y
      rw [map_add, he, zero_add, hzz]

end

end GoldbachCircleToolkit.EquivariantParity
