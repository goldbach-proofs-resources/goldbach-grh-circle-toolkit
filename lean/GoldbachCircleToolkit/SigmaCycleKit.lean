/-
General `Φ₃`-graph, directed-cycle, closed-set, unit-edge and excess toolkit (pure Mathlib).

`Φ₃(n) = n² + n + 1` is the third cyclotomic value.  This module collects reusable,
application-free facts about the directed graph whose edges `a → b` are the primes `b`
dividing `Φ₃(a)`, about directed cycles realised by lists of naturals, about finite sets
closed under this graph, and about the `3`-reduced cyclotomic output `C₃` and the excess of
an edge.  Nothing is specialised to a particular application: every statement holds for
arbitrary natural numbers, with primality assumptions only where the mathematics needs them.

Main results:
* `phi3` (`Φ₃(n) = n² + n + 1`), `edge` (`b` prime and `b ∣ Φ₃(a)`), and `edge_irrefl`:
  no prime is a `Φ₃`-successor of itself;
* `phi3_three_dvd_iff`: `3 ∣ phi3 p ↔ p % 3 = 1` (no primality hypothesis is needed);
* `edge_target_mod_three`: a prime target of an edge that is not `3` is `≡ 1 (mod 3)`, and
  `phi3_factor_order_eq_three`: such a target has `orderOf (p : ZMod q) = 3`;
* `isCycle l`: a cycle is a list with at least two entries that are distinct primes whose
  cyclically-consecutive pairs (including the wrap-around) are edges;
* `exists_cycle_of_periodic` and `closed_set_has_cycle`: a periodic orbit, resp. a nonempty
  finite set in which every element has an outgoing edge staying in the set, contains a
  directed cycle of pairwise distinct vertices;
* `no_selfclosed_cycle_all_mod_three`: a self-closed cycle of distinct primes all `≡ 1
  (mod 3)` is impossible, because `3 ∣ phi3 p` forces the prime `3` to be a vertex;
* `C3`, `C3_dvd_phi3`, `C3_gt`: the `3`-reduced cyclotomic output still grows past its input
  (`C3_gt`, for every `q ≥ 2`);
* `excess`, `excess_one_gt`: an edge of excess `1` is strictly increasing;
* `no_infinite_strict_chain_in_finite_set`: a strictly increasing sequence of naturals has
  infinite range (the abstract termination pattern of unit-edge chains).

Mathematical source: classical elementary number theory (the order of `p` modulo a prime
divisor of `Φ₃(p)`, the `3`-reduced cyclotomic output) and the pigeonhole / minimal-period
argument for directed cycles.  Literature context for the graph itself: Fathi's
odd-perfect-number preprints (Zenodo records 21794507 / 21776157 / 21970592) and BVZ
arXiv:1908.09420v3 study the `Φ₃` sigma-graph and unit-edge chains; no result of theirs is
used here as a hypothesis, and no odd-perfect-number structure (Euler form, perfectness,
special prime) is assumed.

Attribution: adapted (not an independent rewrite) from the workspace-local platform modules
`Conjectures.OddPerfect.RedBLongSigmaCycles`, `Conjectures.OddPerfect.RedBReceiverCoreBase`,
`Conjectures.OddPerfect.RedBReceiverCore`, `Conjectures.OddPerfect.RedBUnitEdgeChain` and
`Conjectures.OddPerfect.RedBPhi3Primitive` (Apache-2.0, `goldbach-proofs`; see the repository
`LICENSE`), which are original Lean formalizations of the same lemmas for the
odd-perfect-number programme.  All odd-perfect-number-specific hypotheses of those modules
are dropped here.  No third-party source is copied wholesale; full attribution lives in
`docs/attribution.d/SigmaCycleKit.md`.
-/
import Mathlib

namespace GoldbachCircleToolkit.SigmaCycleKit

/-! ## The `Φ₃`-graph -/

/-- The third cyclotomic value `Φ₃(n) = n ^ 2 + n + 1`. -/
def phi3 (n : ℕ) : ℕ := n ^ 2 + n + 1

/-- A `Φ₃`-edge `a → b`: `b` is prime and divides `Φ₃(a)`.  The source `a` is an arbitrary
natural number; in graph applications it is a prime. -/
def edge (a b : ℕ) : Prop := b.Prime ∧ b ∣ phi3 a

/-- `Φ₃(p)` modulo `3` only depends on `p` modulo `3`: if `p = 3 * k + r`, then
`Φ₃(p) % 3 = Φ₃(r) % 3`. -/
lemma phi3_mod_three {p k r : ℕ} (hp : p = 3 * k + r) : phi3 p % 3 = phi3 r % 3 := by
  have h : phi3 (3 * k + r) = 3 * (3 * k ^ 2 + 2 * k * r + k) + (r ^ 2 + r + 1) := by
    rw [phi3]
    ring
  rw [hp, h, Nat.mul_add_mod]
  rfl

/-- `(p - 1) * (p + 2) + 3 = Φ₃(p)` for `1 ≤ p`. -/
lemma phi3_eq_sub_mul_add_three {p : ℕ} (hp1 : 1 ≤ p) :
    (p - 1) * (p + 2) + 3 = phi3 p := by
  set k := p - 1 with hk
  have hpk : p = k + 1 := by
    rw [hk]
    exact (Nat.sub_add_cancel hp1).symm
  rw [hpk, phi3]
  ring

/-- `p ^ 3 = (p - 1) * Φ₃(p) + 1` for `1 ≤ p`. -/
lemma cube_eq_sub_mul_phi3_add_one {p : ℕ} (hp1 : 1 ≤ p) :
    p ^ 3 = (p - 1) * phi3 p + 1 := by
  set k := p - 1 with hk
  have hpk : p = k + 1 := by
    rw [hk]
    exact (Nat.sub_add_cancel hp1).symm
  rw [hpk, phi3]
  ring

/-- A prime dividing `Φ₃(p)` forces `p ≥ 1`. -/
lemma one_le_of_dvd_phi3 {p q : ℕ} (hq : q.Prime) (h : q ∣ phi3 p) : 1 ≤ p := by
  by_contra hle
  have hp0 : p = 0 := by omega
  rw [hp0, phi3] at h
  norm_num at h
  exact hq.ne_one h

/-- `3 ∣ Φ₃(p)` iff `p ≡ 1 (mod 3)`.  (The version in the platform module carries redundant
`p` prime and `3 ≤ p` hypotheses; here the equivalence holds for every natural number.) -/
lemma phi3_three_dvd_iff (p : ℕ) : 3 ∣ phi3 p ↔ p % 3 = 1 := by
  have hlt : p % 3 < 3 := Nat.mod_lt p (by decide : 0 < 3)
  have hdec : p = 3 * (p / 3) + p % 3 := (Nat.div_add_mod p 3).symm
  constructor
  · intro h3
    have hmod0 : phi3 p % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3
    rw [phi3_mod_three hdec] at hmod0
    rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h | h
    · rw [h] at hmod0
      norm_num [phi3] at hmod0
    · exact h
    · rw [h] at hmod0
      norm_num [phi3] at hmod0
  · intro hmod1
    refine Nat.dvd_iff_mod_eq_zero.mpr ?_
    rw [phi3_mod_three hdec, hmod1]
    norm_num [phi3]

/-- No prime is a `Φ₃`-successor of itself. -/
lemma edge_irrefl {p : ℕ} (hp : p.Prime) : ¬ edge p p := by
  rintro ⟨-, hdvd⟩
  have hsplit : p ∣ p ^ 2 + p := ⟨p + 1, by ring⟩
  have h1 : p ∣ p ^ 2 + p + 1 := hdvd
  have h2 : p ∣ 1 := (Nat.dvd_add_right hsplit).1 h1
  exact hp.not_dvd_one h2

/-- A prime target `q ≠ 3` of a `Φ₃`-edge is `≡ 1 (mod 3)`.  This is the `edge`-level form of
`phi3_prime_factor_mod3` from the platform module `RedBPhi3Primitive`; no primality
hypothesis on the source `p` is needed. -/
lemma edge_target_mod_three {p q : ℕ} (h : edge p q) (hq3 : q ≠ 3) : q % 3 = 1 := by
  obtain ⟨hq, hqdvd⟩ := h
  have hp1 : 1 ≤ p := one_le_of_dvd_phi3 hq hqdvd
  -- `q ∤ p`
  have hqnp : ¬ q ∣ p := by
    intro hqp
    have hsum : q ∣ p ^ 2 + p := by
      rcases hqp with ⟨d, hd⟩
      refine ⟨d * (p + 1), ?_⟩
      rw [hd]
      ring
    have h1 : q ∣ p ^ 2 + p + 1 := hqdvd
    exact hq.not_dvd_one ((Nat.dvd_add_right hsum).1 h1)
  -- `q ∤ p - 1`
  have hqnp1 : ¬ q ∣ p - 1 := by
    intro hqp1
    have hprod : q ∣ (p - 1) * (p + 2) := dvd_mul_of_dvd_left hqp1 (p + 2)
    have heq : (p - 1) * (p + 2) + 3 = phi3 p := phi3_eq_sub_mul_add_three hp1
    have hsum' : q ∣ (p - 1) * (p + 2) + 3 := by
      rw [heq]
      exact hqdvd
    have h3 : q ∣ 3 := (Nat.dvd_add_right hprod).1 hsum'
    exact hq3 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).1 h3)
  -- Fermat's little theorem and the order-`3` structure of `p` modulo `q`
  have hpcop : p.Coprime q := Nat.coprime_comm.mp ((hq.coprime_iff_not_dvd).2 hqnp)
  have hfermat : p ^ (q - 1) ≡ 1 [MOD q] := Nat.ModEq.pow_card_sub_one_eq_one hq hpcop
  have h0 : p ^ 2 + p + 1 ≡ 0 [MOD q] := (Nat.modEq_zero_iff_dvd).2 hqdvd
  have hp3mod : p ^ 3 ≡ 1 [MOD q] := by
    have hprod0 : (p - 1) * (p ^ 2 + p + 1) ≡ 0 [MOD q] := h0.mul_left (p - 1)
    have hsum1 : (p - 1) * (p ^ 2 + p + 1) + 1 ≡ 1 [MOD q] := by
      have hrefl : 1 ≡ 1 [MOD q] := Nat.ModEq.rfl
      simpa using hprod0.add hrefl
    rw [cube_eq_sub_mul_phi3_add_one hp1]
    exact hsum1
  have hpne1 : ¬ p ≡ 1 [MOD q] := by
    intro hp1'
    have hqp1 : q ∣ p - 1 := (Nat.modEq_iff_dvd' hp1).1 hp1'.symm
    exact hqnp1 hqp1
  -- `p` has order `3` modulo `q`, hence `3 ∣ q - 1`
  have h3dvd : 3 ∣ q - 1 := by
    have hdiv := Nat.div_add_mod (q - 1) 3
    have hdecomp : p ^ (q - 1) = (p ^ 3) ^ ((q - 1) / 3) * p ^ ((q - 1) % 3) := by
      conv_lhs => rw [← hdiv]
      rw [pow_add, pow_mul]
    have hpr : p ^ ((q - 1) % 3) ≡ 1 [MOD q] := by
      have hA : (p ^ 3) ^ ((q - 1) / 3) ≡ 1 [MOD q] := by
        simpa using hp3mod.pow ((q - 1) / 3)
      have hB : (p ^ 3) ^ ((q - 1) / 3) * p ^ ((q - 1) % 3) ≡
          p ^ ((q - 1) % 3) [MOD q] := by
        have hrefl : p ^ ((q - 1) % 3) ≡ p ^ ((q - 1) % 3) [MOD q] := Nat.ModEq.rfl
        simpa using hA.mul hrefl
      have hC : p ^ (q - 1) ≡ p ^ ((q - 1) % 3) [MOD q] := by
        rw [hdecomp]
        exact hB
      exact hC.symm.trans hfermat
    have hr_lt : (q - 1) % 3 < 3 := Nat.mod_lt (q - 1) (by decide : 0 < 3)
    by_cases hr1 : (q - 1) % 3 = 1
    · have hp1' : p ≡ 1 [MOD q] := by simpa [hr1] using hpr
      exact (hpne1 hp1').elim
    · by_cases hr2 : (q - 1) % 3 = 2
      · have hp2 : p ^ 2 ≡ 1 [MOD q] := by simpa [hr2] using hpr
        have hp1' : p ≡ 1 [MOD q] := by
          have hmult : p * p ^ 2 ≡ p [MOD q] := by simpa using hp2.mul_left p
          have heq : p * p ^ 2 = p ^ 3 := by ring
          have hp3p : p ^ 3 ≡ p [MOD q] := by simpa [heq] using hmult
          exact hp3p.symm.trans hp3mod
        exact (hpne1 hp1').elim
      · have hr0 : (q - 1) % 3 = 0 := by omega
        rwa [Nat.dvd_iff_mod_eq_zero]
  rcases h3dvd with ⟨k, hk⟩
  have hq_eq : q = 3 * k + 1 := by
    have hq1 : 1 ≤ q := hq.one_lt.le
    omega
  rw [hq_eq, Nat.mul_add_mod]

/-- A prime `q ≠ 3` dividing `Φ₃(p)` is the order-`3` element `p` in `(ZMod q)ˣ`:
`orderOf (p : ZMod q) = 3`.  (General form of `RedBPhi3Primitive.phi3_factor_order_eq_three`
without a primality hypothesis on the source `p`.) -/
lemma phi3_factor_order_eq_three {p q : ℕ} (hq : q.Prime) (h : q ∣ phi3 p) (h3 : q ≠ 3) :
    orderOf (p : ZMod q) = 3 := by
  have hp1 : 1 ≤ p := one_le_of_dvd_phi3 hq h
  -- `(p : ZMod q) ^ 3 = 1`
  have h3pow : (p : ZMod q) ^ 3 = 1 := by
    have hcubedvd : q ∣ p ^ 3 - 1 := by
      have hfac : p ^ 3 - 1 = (p - 1) * phi3 p := by
        have hadd : p ^ 3 = (p - 1) * phi3 p + 1 := cube_eq_sub_mul_phi3_add_one hp1
        omega
      rw [hfac]
      exact dvd_mul_of_dvd_right h (p - 1)
    have hmod : p ^ 3 ≡ 1 [MOD q] :=
      ((Nat.modEq_iff_dvd' (Nat.succ_le_of_lt (pow_pos hp1 3))).2 hcubedvd).symm
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff (p ^ 3) 1 q]
    exact hmod
  -- `(p : ZMod q) ≠ 1`
  have hpne1 : (p : ZMod q) ≠ 1 := by
    have hqnp1 : ¬ q ∣ p - 1 := by
      intro hqp1
      have hprod : q ∣ (p - 1) * (p + 2) := dvd_mul_of_dvd_left hqp1 (p + 2)
      have heq : (p - 1) * (p + 2) + 3 = phi3 p := phi3_eq_sub_mul_add_three hp1
      have hsum' : q ∣ (p - 1) * (p + 2) + 3 := by
        rw [heq]
        exact h
      have h3' : q ∣ 3 := (Nat.dvd_add_right hprod).1 hsum'
      exact h3 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).1 h3')
    intro hp1'
    have hmod : p ≡ 1 [MOD q] := by
      rw [← ZMod.natCast_eq_natCast_iff p 1 q]
      simpa using hp1'
    exact hqnp1 ((Nat.modEq_iff_dvd' hp1).1 hmod.symm)
  exact orderOf_eq_prime (x := (p : ZMod q)) (p := 3) h3pow hpne1

/-! ## Directed cycles realised by lists -/

/-- Rotate a list one step to the left: `[a, b, c] ↦ [b, c, a]`. -/
def rotate (l : List ℕ) : List ℕ :=
  match l with
  | [] => []
  | a :: as => as ++ [a]

/-- A `Φ₃`-cycle: a list of at least two entries that are distinct primes, every
cyclically-consecutive pair (including the wrap from the last entry back to the first) being
a `Φ₃`-edge. -/
def isCycle (l : List ℕ) : Prop :=
  2 ≤ l.length ∧ l.Nodup ∧ (∀ x ∈ l, x.Prime) ∧
    ∀ e ∈ l.zip (rotate l), edge e.1 e.2

/-! ## From periodic orbits and closed sets to directed cycles -/

/-- Cyclic successor on `Fin n`: `i` is sent to `i + 1` modulo `n`. -/
def finSucc {n : ℕ} (hn : 0 < n) : Fin n → Fin n :=
  fun i => ⟨Nat.mod (i.1 + 1) n, Nat.mod_lt (i.1 + 1) hn⟩

/-- If `f` maps `y` back to itself after some positive number of iterations, then the orbit of
`y` under `f` contains a directed cycle of pairwise distinct points. -/
lemma exists_cycle_of_periodic {α : Type*} (f : α → α) (y : α)
    (hper : ∃ d : ℕ, 0 < d ∧ (f^[d]) y = y) :
    ∃ n : ℕ, ∃ hn : 0 < n,
      Function.Injective (fun i : Fin n => (f^[i.1]) y) ∧
      ∀ i : Fin n, f ((f^[i.1]) y) = (f^[(finSucc hn i).1]) y := by
  classical
  let P : ℕ → Prop := fun d => 0 < d ∧ (f^[d]) y = y
  let d := Nat.find hper
  have hd_spec : P d := Nat.find_spec hper
  have hdpos : 0 < d := hd_spec.1
  have hd_period : (f^[d]) y = y := hd_spec.2
  have hd_min : ∀ e : ℕ, 0 < e → e < d → (f^[e]) y ≠ y := by
    intro e hepos helt he
    exact (Nat.find_min hper helt) ⟨hepos, he⟩
  refine ⟨d, hdpos, ?_, ?_⟩
  · have hbad : ∀ u v : Fin d, u.1 < v.1 → (f^[u.1]) y = (f^[v.1]) y → False := by
      intro u v huv huv_eq
      have hsub : (f^[d - (v.1 - u.1)]) y = y := by
        calc (f^[d - (v.1 - u.1)]) y
            = (f^[(d - v.1) + u.1]) y := congrArg (fun e => (f^[e]) y) (by omega)
          _ = (f^[d - v.1]) ((f^[u.1]) y) := Function.iterate_add_apply f (d - v.1) u.1 y
          _ = (f^[d - v.1]) ((f^[v.1]) y) := congrArg (fun z => (f^[d - v.1]) z) huv_eq
          _ = (f^[(d - v.1) + v.1]) y := (Function.iterate_add_apply f (d - v.1) v.1 y).symm
          _ = (f^[d]) y := congrArg (fun e => (f^[e]) y) (by omega)
          _ = y := hd_period
      exact hd_min (d - (v.1 - u.1)) (by omega) (by omega) hsub
    intro a b hab
    rcases Nat.lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact False.elim (hbad a b hlt hab)
    · exact Fin.ext heq
    · exact False.elim (hbad b a hgt hab.symm)
  · intro i
    rw [← Function.iterate_succ_apply' f]
    change (f^[i.1 + 1]) y = (f^[Nat.mod (i.1 + 1) d]) y
    by_cases h : i.1 + 1 = d
    · have hmod0 : Nat.mod d d = 0 := Nat.mod_self d
      rw [h, hmod0, Function.iterate_zero_apply f]
      exact hd_period
    · have hlt : i.1 + 1 < d := by
        have hle : i.1 + 1 ≤ d := by omega
        exact Nat.lt_of_le_of_ne hle h
      have hmod : Nat.mod (i.1 + 1) d = i.1 + 1 := Nat.mod_eq_of_lt hlt
      rw [hmod]

/-- A nonempty finite set in which every element has an outgoing `r`-edge staying inside the
set contains a directed cycle of pairwise distinct vertices.  This is the abstract
pigeonhole/minimal-period argument of `RedBReceiverCoreBase.closed_set_has_cycle`, stated for
an arbitrary relation instead of the concrete `Φ₃`-successor. -/
lemma closed_set_has_cycle {α : Type*} (S : Finset α) (r : α → α → Prop) (hne : S.Nonempty)
    (hout : ∀ p ∈ S, ∃ q ∈ S, r p q) :
    ∃ n : ℕ, ∃ hn : 0 < n, ∃ p : Fin n → α,
      Function.Injective p ∧ (∀ i : Fin n, p i ∈ S) ∧
        ∀ i : Fin n, r (p i) (p (finSucc hn i)) := by
  classical
  obtain ⟨p0, hp0⟩ := hne
  let f : α → α := fun p => if hp : p ∈ S then Classical.choose (hout p hp) else p
  have hf_mem : ∀ p : α, p ∈ S → f p ∈ S := by
    intro p hp
    dsimp only [f]
    rw [dite_eq_left hp]
    exact (Classical.choose_spec (hout p hp)).1
  have hf_edge : ∀ p : α, p ∈ S → r p (f p) := by
    intro p hp
    dsimp only [f]
    rw [dite_eq_left hp]
    exact (Classical.choose_spec (hout p hp)).2
  have horbit : ∀ i : ℕ, (f^[i]) p0 ∈ S := by
    intro i
    induction i with
    | zero => rw [Function.iterate_zero_apply f]; exact hp0
    | succ i ih => rw [Function.iterate_succ_apply' f]; exact hf_mem ((f^[i]) p0) ih
  have hcard_lt : S.card < (Finset.range (S.card + 1)).card := by
    rw [Finset.card_range]
    omega
  have hcollision : ∃ a ∈ Finset.range (S.card + 1), ∃ b ∈ Finset.range (S.card + 1),
      a ≠ b ∧ (f^[a]) p0 = (f^[b]) p0 :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt (fun i _hi => horbit i)
  obtain ⟨a, _ha, b, _hb, hab_ne, hab_eq⟩ := hcollision
  obtain ⟨m, n, hmn, hmn_eq⟩ : ∃ m n : ℕ, m < n ∧ (f^[m]) p0 = (f^[n]) p0 := by
    rcases Nat.lt_or_gt_of_ne hab_ne with hlt | hgt
    · exact ⟨a, b, hlt, hab_eq⟩
    · exact ⟨b, a, hgt, hab_eq.symm⟩
  let y := (f^[m]) p0
  have hper : ∃ d : ℕ, 0 < d ∧ (f^[d]) y = y := by
    refine ⟨n - m, by omega, ?_⟩
    dsimp only [y]
    calc (f^[n - m]) ((f^[m]) p0)
        = (f^[(n - m) + m]) p0 := (Function.iterate_add_apply f (n - m) m p0).symm
      _ = (f^[n]) p0 := congrArg (fun e => (f^[e]) p0) (by omega)
      _ = (f^[m]) p0 := hmn_eq.symm
  obtain ⟨k, hk, hinj, hcycle⟩ := exists_cycle_of_periodic f y hper
  refine ⟨k, hk, fun i => (f^[i.1]) y, hinj, ?_, ?_⟩
  · intro i
    dsimp only
    rw [← Function.iterate_add_apply]
    exact horbit (i.1 + m)
  · intro i
    have hmem : (f^[i.1]) y ∈ S := by
      rw [← Function.iterate_add_apply]
      exact horbit (i.1 + m)
    have hedge : r ((f^[i.1]) y) (f ((f^[i.1]) y)) := hf_edge _ hmem
    rw [hcycle i] at hedge
    exact hedge

/-! ## Self-closed cycles with all entries `≡ 1 (mod 3)` -/

/-- A self-closed cycle of distinct primes all `≡ 1 (mod 3)` is impossible: every such prime
`p` satisfies `3 ∣ Φ₃(p)`, so self-closure would require the prime `3` to be one of the
vertices, contradicting `3 % 3 = 1`.  (The distinctness and primality hypotheses are not
needed for the contradiction; they are kept as the intended graph-theoretic reading, cf.
`RedBReceiverCoreBase.no_selfclosed_k_cycle`.) -/
lemma no_selfclosed_cycle_all_mod_three {k : ℕ} (hk : 0 < k) (p : Fin k → ℕ)
    (_hinj : Function.Injective p) (_hprime : ∀ i : Fin k, (p i).Prime)
    (hmod1 : ∀ i : Fin k, p i % 3 = 1)
    (hclosed : ∀ i : Fin k, ∀ q : ℕ, q.Prime → q ∣ phi3 (p i) → ∃ j : Fin k, p j = q) :
    False := by
  let i0 : Fin k := ⟨0, hk⟩
  have h3dvd : 3 ∣ phi3 (p i0) := (phi3_three_dvd_iff (p i0)).2 (hmod1 i0)
  obtain ⟨j, hj⟩ := hclosed i0 3 (by decide : Nat.Prime 3) h3dvd
  have hjmod : p j % 3 = 1 := hmod1 j
  rw [hj] at hjmod
  norm_num at hjmod

/-! ## The `3`-reduced cyclotomic output `C₃` -/

/-- The `3`-reduced cyclotomic output `C₃(q) = Φ₃(q) / gcd(Φ₃(q), 3)`; for an odd prime `q`
this is `(q² + q + 1)/3` when `q ≡ 1 (mod 3)`, and `q² + q + 1` otherwise.  (Same definition
as `OddPerfectUnitEdgeKit.C3`, with `Φ₃` written through `phi3`.) -/
def C3 (q : ℕ) : ℕ := phi3 q / Nat.gcd (phi3 q) 3

/-- `C₃(q)` divides `Φ₃(q)`. -/
lemma C3_dvd_phi3 (q : ℕ) : C3 q ∣ phi3 q := by
  dsimp only [C3]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (phi3 q) 3)

/-- **`C₃` grows**: for every `q ≥ 2` (in particular every odd prime), `q < C₃(q)`.  This
strictly generalises `OddPerfectUnitEdgeKit.C3_gt` (which assumes `q` prime and odd and reads
the cyclotomic value through `q ^ 2 + q + 1`): neither primality nor oddness is needed. -/
lemma C3_gt {q : ℕ} (hq : 2 ≤ q) : q < C3 q := by
  have hgdvd : Nat.gcd (phi3 q) 3 ∣ 3 := Nat.gcd_dvd_right (phi3 q) 3
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).1 hgdvd with hg1 | hg3
  · -- `gcd = 1`, so `C₃(q) = Φ₃(q) > q`
    dsimp only [C3]
    rw [hg1, Nat.div_one, phi3]
    nlinarith
  · -- `gcd = 3`, so `C₃(q) = Φ₃(q)/3 > q` (then `3 ∣ Φ₃(q)`, so `q ≠ 2` and `q ≥ 3`)
    dsimp only [C3]
    rw [hg3, phi3]
    have h3dvd : 3 ∣ phi3 q := by
      rw [← hg3]
      exact Nat.gcd_dvd_left (phi3 q) 3
    have hqmod : q % 3 = 1 := (phi3_three_dvd_iff q).1 h3dvd
    have hq3 : 3 ≤ q := by
      have hqne2 : q ≠ 2 := by
        intro h
        rw [h] at hqmod
        norm_num at hqmod
      omega
    have hq_sq : 3 * q ≤ q ^ 2 := by
      simpa [pow_two] using (Nat.mul_le_mul_right q hq3)
    have h3qle : 3 * (q + 1) ≤ q ^ 2 + q + 1 := by
      calc 3 * (q + 1) = 3 * q + 3 := by ring
        _ ≤ q ^ 2 + 3 := Nat.add_le_add_right hq_sq 3
        _ ≤ q ^ 2 + q + 1 := by omega
    have hqle : q + 1 ≤ (q ^ 2 + q + 1) / 3 :=
      (Nat.le_div_iff_mul_le (by norm_num : 0 < 3)).2 (by simpa [Nat.mul_comm] using h3qle)
    omega

/-! ## The excess of an edge -/

/-- The excess `Φ₃(p)/(3q)` of a `Φ₃`-edge `p → q`. -/
def excess (p q : ℕ) : ℕ := phi3 p / (3 * q)

/-- **An excess-1 edge is strictly increasing**: if `p → q` is a `Φ₃`-edge with `q ≠ 3`,
`p ≡ 1 (mod 3)` and excess `1`, then `p < q`.  (General form of
`RedBReceiverCore.excess_one_gt`, with the odd-perfect-number context removed.) -/
lemma excess_one_gt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : q ≠ 3)
    (hmod : p % 3 = 1) (hqdvd : q ∣ phi3 p) (hexc : excess p q = 1) : p < q := by
  have hp3 : 3 ≤ p := by
    have h2 : 2 ≤ p := hp.two_le
    have hpne3 : p ≠ 3 := by
      intro h
      subst h
      norm_num at hmod
    have hpne2 : p ≠ 2 := by
      intro h
      subst h
      norm_num at hmod
    omega
  have h3dvd : 3 ∣ phi3 p := (phi3_three_dvd_iff p).2 hmod
  have hcop : Nat.Coprime 3 q :=
    (Nat.coprime_primes (by decide : Nat.Prime 3) hq).2 (Ne.symm hq3)
  have h3q_dvd : 3 * q ∣ phi3 p := hcop.mul_dvd_of_dvd_of_dvd h3dvd hqdvd
  have hphi_eq : phi3 p = 3 * q * excess p q := by
    dsimp only [excess]
    exact (Nat.mul_div_cancel' h3q_dvd).symm
  have h3q_eq : phi3 p = 3 * q := by
    rw [hexc] at hphi_eq
    simpa using hphi_eq
  have hmul : 3 * p < phi3 p := by
    have hphi : phi3 p = p ^ 2 + p + 1 := by rw [phi3]
    rw [hphi]
    have hsub_pos : 0 < p - 1 := by omega
    have hsq_pos : 0 < (p - 1) ^ 2 := pow_pos hsub_pos 2
    nlinarith
  rw [h3q_eq] at hmul
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- A strictly increasing sequence of naturals has infinite range: there is no `ℕ`-valued
strictly increasing sequence all of whose values lie in a fixed finite set.  This is the
abstract termination pattern of unit-edge chains (cf.
`OddPerfectUnitEdgeKit.no_infinite_unit_edge_chain`, which additionally assumes the values
are exponent-2 prime factors of an odd perfect number). -/
lemma no_infinite_strict_chain_in_finite_set {S : Finset ℕ} (f : ℕ → ℕ)
    (hmem : ∀ k, f k ∈ S) (hstrict : ∀ k, f k < f (k + 1)) : False := by
  let M := S.sup id
  have hM : ∀ p ∈ S, p ≤ M := fun p hp => Finset.le_sup (f := id) hp
  have hle : ∀ k, f k ≤ M := fun k => hM (f k) (hmem k)
  have hge : ∀ k, f 0 + k ≤ f k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hstep := hstrict k
        omega
  have hcontra : f 0 + (M + 1) ≤ M := by
    calc f 0 + (M + 1) ≤ f (M + 1) := hge (M + 1)
      _ ≤ M := hle (M + 1)
  omega

end GoldbachCircleToolkit.SigmaCycleKit
