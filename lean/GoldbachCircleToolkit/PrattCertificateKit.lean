import Mathlib

/-!
# Pratt certificates checked by structural recursion

A Pratt (Lucas) certificate proves `p` prime from a witness `a` with `a ^ (p - 1) = 1` modulo `p`
and `a ^ ((p - 1) / q) ≠ 1` for every prime `q` dividing `p - 1`, provided each such `q` is
already known to be prime.  A certificate is therefore a list of nodes `(p, a, factors)` in which
every node only relies on primes certified by earlier nodes or on `2`, and the whole list is
checked in one pass.

Kernel reduction cannot evaluate `Nat.pow` on numbers of cryptographic size, and `decide` on
`Nat.Prime p` for `p` near `10 ^ 12` runs trial division past the default recursion depth.  This
module defines a fuelled modular exponentiation, proves that it agrees with exponentiation in
`ZMod p`, and packages the check as a `Bool`-valued function with a soundness theorem.

Main results:

* `modPowAux_lt`          : every value produced stays below the modulus;
* `modPowAux_cast`        : the fuelled computation computes `acc * a ^ e` in `ZMod m`;
* `dvd_stripPow`          : stripping a prime `q` keeps every other prime factor;
* `dvd_foldl_stripPow`    : the same for a whole list of stripped primes;
* `checkNode_prime`       : one node whose cited primes are prime certifies its own `p`;
* `checkNodes_prime_of`   : a list that reduces to `true` certifies the `p` of every node;
* `checkNodes_prime`      : the same starting from no already-certified prime.

The list `prev` lets a caller reuse primes certified by an earlier run.  The fuel is an explicit
argument; each node records `p < 2 ^ fuel`, which is exactly the bound the soundness proof needs
to know that the exponentiation did not run out of fuel.  Everything here is elementary and
unconditional.  The module produces no certificates; it only turns a list that a caller supplies
into primality proofs, and it never uses the kernel-bypassing decidability tactic.

## Attribution

Adapted from two proofs in the upstream task repository
`CGandGameEngineLearner/goldbach-proofs` (Apache-2.0):
`Conjectures.Goldbach.FiniteSharedLucasCertificates`
(`lean/Conjectures/Goldbach/FiniteSharedLucasCertificates.lean`) and the private checker of
`lean/Conjectures/Goldbach/FiniteStandardMiddle2p56NextBlock.lean`.  Both upstream versions are
specialised to a single task and hard-code the fuel; this module is the task-independent form
with the fuel and the already-certified list as explicit parameters.
-/

namespace GoldbachCircleToolkit.PrattCertificate

/-- Fuelled modular exponentiation, accumulating `acc * a ^ e` modulo `m`.
The fuel bounds the binary length of the exponent, so `fuel ≥ log₂ (e + 1)` suffices. -/
def modPowAux (fuel a e m acc : ℕ) : ℕ :=
  match fuel with
  | 0 => acc
  | fuel + 1 =>
    if e = 0 then acc
    else
      modPowAux fuel ((a * a) % m) (e / 2) m
        (if e % 2 = 1 then (acc * a) % m else acc)

/-- Every value produced by `modPowAux` is below `m` once the initial accumulator is. -/
theorem modPowAux_lt {m : ℕ} (hm : 0 < m) :
    ∀ (fuel a e acc : ℕ), acc < m → modPowAux fuel a e m acc < m
  | 0, _, _, _, hacc => hacc
  | fuel + 1, a, e, acc, hacc => by
    rw [modPowAux]
    split
    · exact hacc
    · rename_i he0
      by_cases hodd : e % 2 = 1
      · rw [ite_eq_left hodd]
        exact modPowAux_lt hm fuel ((a * a) % m) (e / 2) ((acc * a) % m) (Nat.mod_lt _ hm)
      · rw [ite_eq_right hodd]
        exact modPowAux_lt hm fuel ((a * a) % m) (e / 2) acc hacc

/-- `modPowAux` computes `acc * a ^ e` in `ZMod m`, as soon as the fuel covers the exponent. -/
theorem modPowAux_cast (m : ℕ) :
    ∀ (fuel a e acc : ℕ), e < 2 ^ fuel →
      ((modPowAux fuel a e m acc : ℕ) : ZMod m) = (acc : ZMod m) * (a : ZMod m) ^ e
  | 0, _, e, _, he => by
    have he0 : e = 0 := by simpa using he
    subst he0
    simp [modPowAux]
  | fuel + 1, a, e, acc, he => by
    rw [modPowAux]
    have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
    have he2 : e / 2 < 2 ^ fuel := by omega
    have he_eq : e = 2 * (e / 2) + e % 2 := by omega
    split
    · rename_i he0
      subst he0; simp
    · rename_i he0
      by_cases hodd : e % 2 = 1
      · rw [ite_eq_left hodd, modPowAux_cast m fuel ((a * a) % m) (e / 2) ((acc * a) % m) he2]
        push_cast [ZMod.natCast_mod]
        conv_rhs => rw [he_eq, hodd]
        rw [pow_add, pow_one, pow_mul]
        ring
      · rw [ite_eq_right hodd, modPowAux_cast m fuel ((a * a) % m) (e / 2) acc he2]
        push_cast [ZMod.natCast_mod]
        have h0 : e % 2 = 0 := by omega
        conv_rhs => rw [he_eq, h0, Nat.add_zero]
        rw [pow_mul]
        ring

/-- Strip every factor of `q` from `n`, with an explicit step budget. -/
def stripPow (fuel q n : ℕ) : ℕ :=
  match fuel with
  | 0 => n
  | fuel + 1 => if n % q = 0 then stripPow fuel q (n / q) else n

/-- A prime `r` that divides `n` and differs from the prime `q` still divides what is left after
stripping every factor of `q`. -/
theorem dvd_stripPow {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : r ≠ q) :
    ∀ (fuel n : ℕ), r ∣ n → r ∣ stripPow fuel q n
  | 0, _, h => h
  | fuel + 1, n, h => by
    rw [stripPow]
    split
    · rename_i hmod
      apply dvd_stripPow hq hr hqr fuel
      have hdiv : q * (n / q) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      have hmul : r ∣ q * (n / q) := by rw [hdiv]; exact h
      rcases hr.dvd_mul.mp hmul with hrq | hrn
      · exfalso
        rcases (Nat.dvd_prime hq).mp hrq with rfl | rfl
        · exact hr.ne_one rfl
        · exact hqr rfl
      · exact hrn
    · exact h

/-- Stripping a list of primes, none of which is `r`, keeps `r` as a factor. -/
theorem dvd_foldl_stripPow {r : ℕ} (hr : r.Prime) (fuel : ℕ) :
    ∀ (qs : List ℕ) (n : ℕ), (∀ q ∈ qs, q.Prime) → r ∉ qs → r ∣ n →
      r ∣ qs.foldl (fun m q => stripPow fuel q m) n
  | [], _, _, _, hn => hn
  | q :: qs, n, hqs, hmem, hn => by
    simp only [List.foldl_cons]
    apply dvd_foldl_stripPow hr fuel qs
    · intro x hx; exact hqs x (by simp [hx])
    · intro h; exact hmem (by simp [h])
    · apply dvd_stripPow (hqs q (by simp)) hr
      · intro h; subst h; exact hmem (by simp)
      · exact hn

/-- Check one node against the primes certified so far.  The prime `2` is handled separately: it
is not written into the factor list, so its Lucas condition is checked explicitly. -/
def checkNode (fuel : ℕ) (prev : List ℕ) (node : ℕ × ℕ × List ℕ) : Bool :=
  let p := node.1
  let a := node.2.1
  let fs := node.2.2
  decide (2 < p ∧ p < 2 ^ fuel) &&
  (modPowAux fuel a (p - 1) p 1 = 1) &&
  (modPowAux fuel a ((p - 1) / 2) p 1 ≠ 1) &&
  (fs.all (fun q => prev.elem q && (modPowAux fuel a ((p - 1) / q) p 1 ≠ 1))) &&
  ((2 :: fs).foldl (fun m r => stripPow fuel r m) (p - 1) = 1)

/-- Check a whole certificate, carrying the certified primes forward. -/
def checkNodes (fuel : ℕ) (prev : List ℕ) : List (ℕ × ℕ × List ℕ) → Bool
  | [] => true
  | node :: rest => checkNode fuel prev node && checkNodes fuel (node.1 :: prev) rest

/-- Soundness of a single node: if every prime it cites is prime and the node checks, its own
first component is prime. -/
theorem checkNode_prime {fuel : ℕ} {prev : List ℕ} {node : ℕ × ℕ × List ℕ}
    (hprev : ∀ q ∈ prev, q.Prime) (hcheck : checkNode fuel prev node = true) :
    node.1.Prime := by
  rcases node with ⟨p, a, fs⟩
  simp only [checkNode, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.elem_eq_mem]
    at hcheck
  obtain ⟨⟨⟨⟨⟨hp2, hplt⟩, hpow1⟩, hpow2⟩, hfs⟩, hstrip⟩ := hcheck
  have hp1 : 1 < p := by omega
  have hp0 : 0 < p := by omega
  have hpow1_z : (a : ZMod p) ^ (p - 1) = 1 := by
    have hc := modPowAux_cast p fuel a (p - 1) 1 (by omega)
    rw [hpow1] at hc
    simpa using hc.symm
  have hfs_prime : ∀ q ∈ 2 :: fs, q.Prime := by
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Nat.prime_two
    · exact hprev q (hfs q hq).1
  apply lucas_primality p (a : ZMod p) hpow1_z
  intro q hq hqdvd hpowq
  have hq_mem : q ∈ 2 :: fs := by
    by_contra hnot
    have hdvd1 : q ∣ (2 :: fs).foldl (fun m r => stripPow fuel r m) (p - 1) :=
      dvd_foldl_stripPow hq fuel (2 :: fs) (p - 1) hfs_prime hnot hqdvd
    rw [hstrip] at hdvd1
    exact hq.ne_one (Nat.dvd_one.mp hdvd1)
  have hne : modPowAux fuel a ((p - 1) / q) p 1 ≠ 1 := by
    simp only [List.mem_cons] at hq_mem
    rcases hq_mem with rfl | hq_mem
    · exact hpow2
    · exact (hfs q hq_mem).2
  have hlt : modPowAux fuel a ((p - 1) / q) p 1 < p := modPowAux_lt hp0 fuel a ((p - 1) / q) 1 hp1
  have hdiv_le : (p - 1) / q ≤ p - 1 := Nat.div_le_self (p - 1) q
  have hc := modPowAux_cast p fuel a ((p - 1) / q) 1 (by omega)
  simp only [Nat.cast_one, one_mul] at hc
  rw [hpowq] at hc
  have : Fact (1 < p) := ⟨hp1⟩
  have hval := congrArg ZMod.val hc
  rw [ZMod.val_natCast, ZMod.val_one, Nat.mod_eq_of_lt hlt] at hval
  exact hne hval

/-- Soundness of a certificate: a list that reduces to `true` certifies the first component of
every one of its nodes, given that the primes in `prev` really are prime. -/
theorem checkNodes_prime_of :
    ∀ (nodes : List (ℕ × ℕ × List ℕ)) (fuel : ℕ) (prev : List ℕ), (∀ q ∈ prev, q.Prime) →
      checkNodes fuel prev nodes = true → ∀ node ∈ nodes, node.1.Prime
  | [], _, _, _, _, _, h => by simp at h
  | node :: rest, fuel, prev, hprev, hchk, x, hx => by
    simp only [checkNodes, Bool.and_eq_true] at hchk
    have hnode : node.1.Prime := checkNode_prime hprev hchk.1
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hnode
    · apply checkNodes_prime_of rest fuel (node.1 :: prev) _ hchk.2 x hx
      intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact hnode
      · exact hprev q hq

/-- The plain form: a certificate checked from an empty list of already-certified primes. -/
theorem checkNodes_prime {nodes : List (ℕ × ℕ × List ℕ)} {fuel : ℕ}
    (h : checkNodes fuel [] nodes = true) : ∀ node ∈ nodes, node.1.Prime :=
  checkNodes_prime_of nodes fuel [] (by simp) h

end GoldbachCircleToolkit.PrattCertificate
