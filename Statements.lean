module

public import SixBound

@[expose] public section

set_option autoImplicit false
open Finset
namespace DirectMissing

/-- Boolean matrices and explicit sums, with explicit conditions on entries. -/
theorem direct (n : ℕ) (hn : 0 < n) (A : Fin n → Fin n → Bool)
    (one : ∀ i j, A i j = true → A j i = false)
    (three : ∀ i j k, A i j = true → A j k = true → A k i = false)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (d : ℝ) (hd : 0 ≤ d)
    (rows : ∀ i, d ≤ ∑ j, if A i j then x j else (0 : ℝ)) :
    5 * d^2 ≤ 2 * ∑ i, ∑ j,
      if i ≠ j ∧ A i j = false ∧ A j i = false then x i * x j else (0 : ℝ) := by
  let G := fun i j => A i j = true
  have nv : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have o : Moments.Oriented G := by
    constructor
    intro i j a b
    have f := one i j a
    change A j i = true at b
    rw [b] at f
    contradiction
  have t : ¬Moments.Triangle G := by
    rintro ⟨i,j,k,e,f,a⟩
    have h := three i j k e f
    change A k i = true at a
    rw [a] at h
    contradiction
  have r (i) : d ≤ Moments.step G x i := by
    simpa [Moments.step,Moments.bit,G,ite_mul] using rows i
  have e := Moments.off_diagonal o t (w := x) hx hd r
  have formula : Moments.missing G x = ∑ i, ∑ j,
      if i ≠ j ∧ A i j = false ∧ A j i = false then x i * x j else (0 : ℝ) := by
    unfold Moments.missing Moments.pair Moments.step
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases a : i = j <;> cases h : A i j <;> cases h' : A j i <;>
      simp [Moments.bit,Moments.holes,Moments.blank,G,a,h,h']
  rw [formula] at e
  linarith

#print axioms direct
end DirectMissing

namespace DirectDegree

open Finset

variable {n : ℕ} {A : Fin n → Fin n → Bool}

private theorem noLoops (one : ∀ i j, A i j = true → A j i = false) :
    Moments.Oriented (fun i j => A i j = true) := by
  constructor
  intro i j e f
  have h := one i j e
  simp [f] at h

private theorem degree (i : Fin n) :
    Moments.Six.valency (fun u v => A u v = true) i = #{j | A i j = true} := by
  classical
  unfold Moments.Six.valency
  congr 1
  ext
  simp

/-- A probability distribution with at least two atoms. -/
theorem weighted (one : ∀ i j, A i j = true → A j i = false)
    (three : ∀ i j k, A i j = true → A j k = true → A k i = false)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (total : ∑ i, x i = 1)
    (two : ∃ i j, i ≠ j ∧ 0 < x i ∧ 0 < x j) :
    ∃ i, 0 < x i ∧ (∑ j, if A i j then x j else (0 : ℝ)) <
        (3377 / 10000) * (1 - x i) := by
  have t : ¬ Moments.Triangle (fun i j => A i j = true) := by
    rintro ⟨i,j,k,e,f,a⟩
    have h := three i j k e f
    simp [a] at h
  obtain ⟨i,hi,v⟩ := Moments.Six.strict_weighted_bound (noLoops one) t hx two
  refine ⟨i,hi,?_⟩
  simpa [Moments.step,Moments.bit,Moments.total,ite_mul,total] using v

/-- A statement about the actual outdegrees, with integer arithmetic. -/
theorem forcing (hn : 2 ≤ n)
    (one : ∀ i j, A i j = true → A j i = false)
    (d : ∀ i, 3377 * (n-1) ≤ 10000 * #{j | A i j = true}) :
    ∃ i j k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
      A i j = true ∧ A j k = true ∧ A k i = true := by
  have : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by
    intro e
    have f := congrArg Fin.val e
    contradiction⟩⟩
  have b (i : Fin n) : 3377 * Fintype.card (Fin n) ≤
      10000 * Moments.Six.valency (fun u v => A u v = true) i + 3377 := by
    rw [degree, Fintype.card_fin]
    have h := d i
    omega
  obtain ⟨i,j,k,e,f,g⟩ := Moments.Six.triangle (noLoops one) b
  have ne (a b : Fin n) (h : A a b = true) : a ≠ b := by
    rintro rfl
    have z := one a a h
    simp [h] at z
  exact ⟨i,j,k,ne _ _ e,ne _ _ f,ne _ _ g,e,f,g⟩

theorem finite_orders (hn : 2 ≤ n)
    (order : n ≤ 77 ∨ (n % 3 = 1 ∧ n ≤ 229) ∨ (n % 3 = 2 ∧ n ≤ 152))
    (one : ∀ i j, A i j = true → A j i = false)
    (d : ∀ i, n ≤ 3 * #{j | A i j = true}) :
    ∃ i j k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
      A i j = true ∧ A j k = true ∧ A k i = true := by
  apply forcing hn one
  intro i
  have h := d i
  omega

#print axioms weighted
#print axioms forcing
#print axioms finite_orders
end DirectDegree

end
