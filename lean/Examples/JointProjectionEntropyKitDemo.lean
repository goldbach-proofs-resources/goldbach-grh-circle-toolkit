import GoldbachCircleToolkit.JointProjectionEntropyKit

/-!
# Repeated observations of two summands

The tag g determines the sum a + b. Both the ordered pair (a,b) and
the tag can repeat together, with no upper bound on multiplicity.
-/

open Finset GoldbachCircleToolkit.ProjectionEntropy
open scoped Classical

namespace GoldbachCircleToolkit.JointProjectionEntropyDemo

variable {α γ δ G : Type*} [AddCommGroup G]
  {X : Finset α} {a b : α → G} {g : α → γ}

def coordinates (a b : α → G) (i : Fin 3) := if i=1 then b else a

/-- A pair of observations sharing a tag is determined by three summands. -/
theorem same_sum (agree : ∀ x ∈ X,∀ y ∈ X,g x=g y → a x+b x=a y+b y) :
    PairBound X (join a b) g (coordinates a b) 1 := by
  constructor
  intro Y sub
  let D := (Y.image a) ×ˢ (Y.image b) ×ˢ (Y.image a)
  let recover (p : G × G × G) := ((p.1,p.2.1),(p.2.2,p.1+p.2.1-p.2.2))
  have inc : pairs Y (join a b) g ⊆ D.image recover := by
    intro p hp
    obtain ⟨x,hx,y,hy,t,rfl⟩ := pair_mem.mp hp
    refine mem_image.mpr ⟨(a x,b x,a y),mem_product.mpr ⟨mem_image_of_mem _ hx,
      mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩⟩,?_⟩
    simp only [recover,join,agree x (sub hx) y (sub hy) t,add_sub_cancel_left]
  have v : volume Y (coordinates a b) = (D.card:ℝ) := by
    simp [volume,Fin.prod_univ_succ,coordinates,D]
  rw [one_mul,v]
  exact Nat.cast_le.mpr ((card_le_card inc).trans card_image_le)

theorem conditional_sum (ne : X.Nonempty)
    (agree : ∀ x ∈ X,∀ y ∈ X,g x=g y → a x+b x=a y+b y)
    (s : α → δ) (n : ℕ) (hn : 0 < n) (small : (X.card:ℝ) < 2^n) :
    entropy X (join s (join g (join a b))) + entropy X (join s (join a b)) -
      entropy X (join s g) - entropy X s ≤
    (∑ i, (entropy X (join s (coordinates a b i)) - entropy X s)) + overhead 3 n 2 1 := by
  simpa only [Fintype.card_fin] using joint_collision_entropy
    (same_sum agree) s ne (by norm_num) hn (by norm_num) small

theorem other_summand (agree : ∀ x ∈ X,∀ y ∈ X,g x=g y → a x+b x=a y+b y) :
    PairBound X (join a b) g (coordinates b a) 1 := by
  constructor
  intro Y sub
  let D := (Y.image a) ×ˢ (Y.image b) ×ˢ (Y.image b)
  let recover (p : G × G × G) := ((p.1,p.2.1),(p.1+p.2.1-p.2.2,p.2.2))
  have inc : pairs Y (join a b) g ⊆ D.image recover := by
    intro p hp
    obtain ⟨x,hx,y,hy,t,rfl⟩ := pair_mem.mp hp
    refine mem_image.mpr ⟨(a x,b x,b y),mem_product.mpr ⟨mem_image_of_mem _ hx,
      mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩⟩,?_⟩
    simp only [recover,join,agree x (sub hx) y (sub hy) t,add_sub_cancel_right]
  have v : volume Y (coordinates b a) = (D.card:ℝ) := by
    simp [volume,Fin.prod_univ_succ,coordinates,D,mul_left_comm]
  rw [one_mul,v]
  exact Nat.cast_le.mpr ((card_le_card inc).trans card_image_le)

/-- Count using either third summand. Averaging the logarithmic bounds
lets two coordinates suffice and places weight 3/2 on each. -/
theorem balanced_sum (agree : ∀ x ∈ X,∀ y ∈ X,g x=g y → a x+b x=a y+b y) :
    LogPairs X (join a b) g ![a,b] (fun _ : Fin 2 => 3/2) 0 := by
  refine ⟨fun _ => by norm_num,?_⟩
  intro Y sub ne
  have l := ((same_sum agree).logarithmic (by norm_num)).bound Y sub ne
  have r := ((other_summand agree).logarithmic (by norm_num)).bound Y sub ne
  norm_num [Fin.sum_univ_three,Fin.sum_univ_two,coordinates] at l r ⊢
  linarith only [l,r]

end GoldbachCircleToolkit.JointProjectionEntropyDemo
