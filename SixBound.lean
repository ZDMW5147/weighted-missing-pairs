module

public import SixSlack
public import Signs0
public import Signs1
public import Signs2
public import Signs3
public import Signs4
public import Signs5
public import Signs6
public import Signs7

/-
The degree theorem for directed-triangle-free orientations.
The exact coefficient is 3377/10000. All finite sign and coverage checks
are propositions proved by reduction in the Lean kernel.
-/

@[expose] public section
set_option autoImplicit false

namespace Moments.Six
open Wire

theorem allSigns : all6.All (Good scores) := ⟨⟨⟨Wire.part0,Wire.part4⟩,⟨Wire.part2,Wire.part6⟩⟩,⟨⟨Wire.part1,Wire.part5⟩,⟨Wire.part3,Wire.part7⟩⟩⟩

theorem signs : Negative (formula Wire.scale account.book) := by
  rw [← scores_eq]
  exact Wire.close allSigns

noncomputable section

def target : ℝ := 3377 / 10000

theorem fit : Fits Wire.scale target (33793 / 100000) := by
  constructor <;> norm_num [Wire.scale,target]

theorem uniform_bound : ∃ r : ℝ, 0 < r ∧ r < 3377 / 10000 ∧ Upper r :=
  Slack.uniform fit (by norm_num [target]) signs

theorem ceiling : Upper target := by
  intro W _ D z o nt hx norm
  exact Impossible.degree (sound fit signs) (by norm_num [target]) o nt hx norm

variable {V : Type} [Fintype V] {G : Graph V} {x : Weights V}

theorem weighted_bound (o : Oriented G) (nt : ¬Triangle G)
    (hx : 0 ≤ x) (pos : 0 < total x) :
    ∃ i, step G x i ≤ (3377 / 10000) * (total x - x i) :=
  weighted ceiling o nt hx pos

theorem strict_weighted_bound (o : Oriented G) (nt : ¬Triangle G)
    (hx : 0 ≤ x) (two : ∃ i j, i ≠ j ∧ 0 < x i ∧ 0 < x j) :
    ∃ i, 0 < x i ∧ step G x i < (3377 / 10000) * (total x - x i) :=
  Slack.open_weighted uniform_bound o nt hx two

theorem degree_bound [Nontrivial V] (o : Oriented G) (nt : ¬Triangle G) :
    ∃ i, 10000 * valency G i + 3377 < 3377 * Fintype.card V := by
  obtain ⟨i,hi⟩ := Slack.open_degree uniform_bound o nt
  have aux : (10000 : ℝ) * valency G i + 3377 < 3377 * (Fintype.card V : ℝ) := by
    linarith only [hi]
  exact ⟨i,by exact_mod_cast aux⟩

theorem triangle [Nontrivial V] (o : Oriented G)
    (d : ∀ i, 3377 * Fintype.card V ≤ 10000 * valency G i + 3377) : Triangle G := by
  by_contra nt
  obtain ⟨i,hi⟩ := degree_bound o nt
  exact (d i).not_gt hi

end
end Moments.Six

end

/- Axiom reports -/
#print axioms Moments.Six.allSigns
#print axioms Moments.Six.signs
#print axioms Moments.Six.uniform_bound
#print axioms Moments.Six.ceiling
#print axioms Moments.Six.weighted_bound
#print axioms Moments.Six.strict_weighted_bound
#print axioms Moments.Six.degree_bound
#print axioms Moments.Six.triangle
