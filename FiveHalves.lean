module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Std

/-
Weighted missing pairs in oriented graphs without directed triangles
Lean 4.37.1 and mathlib v4.37.1

Moments.off_diagonal counts ordered pairs of distinct vertices.
Moments.Weighted.strict counts the diagonal as well.
Moments.Bootstrap.prior supplies the ambient degree bound.

All four- and five-position checks reduce inside the kernel. The lists of
integers are data. No hypothesis refers to the optimizer.
-/

@[expose] public section
set_option autoImplicit false

/- 1. Finite directed graphs and the quadratic minimum -/

noncomputable section
open Finset
namespace Moments

variable {V : Type*} [Fintype V]

abbrev Graph (V : Type*) := V → V → Prop
abbrev Weights (V : Type*) := V → ℝ

structure Oriented (G : Graph V) : Prop where
  asymm : ∀ ⦃i j⦄, G i j → ¬ G j i

def Triangle (G : Graph V) : Prop :=
  ∃ i j k, G i j ∧ G j k ∧ G k i

def back (G : Graph V) : Graph V := fun i j => G j i

def blank (G : Graph V) : Graph V :=
  fun i j => ¬ G i j ∧ ¬ G j i

open Classical in
def bit (P : Prop) : ℝ := if P then 1 else 0

@[simp] theorem bit_of_true {P : Prop} (h : P) : bit P = 1 := by simp [bit, h]
@[simp] theorem bit_of_false {P : Prop} (h : ¬ P) : bit P = 0 := by simp [bit, h]

theorem bit_nonneg (P : Prop) : 0 ≤ bit P := by
  unfold bit
  split <;> norm_num

theorem bit_mono {P Q : Prop} (h : P → Q) : bit P ≤ bit Q := by
  by_cases v : P
  · rw [bit_of_true v, bit_of_true (h v)]
  · rw [bit_of_false v]
    exact bit_nonneg _

def total (x : Weights V) : ℝ := ∑ i, x i
def pair (x y : Weights V) : ℝ := ∑ i, x i * y i
def step (G : Graph V) (x : Weights V) : Weights V :=
  fun i => ∑ j, bit (G i j) * x j
omit [Fintype V] in
theorem back_blank (G : Graph V) : back (blank G) = blank G := by
  funext i j
  exact propext and_comm

theorem pair_symm (x y : Weights V) : pair x y = pair y x := by
  simp [pair, mul_comm]

theorem pair_nonneg {x y : Weights V} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ pair x y := sum_nonneg fun i _ => mul_nonneg (hx i) (hy i)

theorem pair_mono {x y z : Weights V} (hx : 0 ≤ x) (h : y ≤ z) :
    pair x y ≤ pair x z := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hx i)

theorem transpose (G : Graph V) (x y : Weights V) :
    pair x (step G y) = pair y (step (back G) x) := by
  unfold pair step back
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem step_nonneg (G : Graph V) {x : Weights V} (hx : 0 ≤ x) : 0 ≤ step G x :=
  fun _ => sum_nonneg fun j _ => mul_nonneg (bit_nonneg _) (hx j)

theorem step_mono (G : Graph V) {x y : Weights V} (hx : x ≤ y) :
    step G x ≤ step G y :=
  fun _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx j) (bit_nonneg _)

theorem continuous_step (G : Graph V) (i : V) : Continuous fun x => step G x i := by
  unfold step
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

def induced (G : Graph V) (p : V → Prop) : Graph {i // p i} := fun i j => G i j

theorem sum_sub_zero (p : V → Prop) [DecidablePred p] (f : Weights V)
    (hf : ∀ i, ¬p i → f i = 0) : (∑ i : {i // p i}, f i) = ∑ i, f i := by
  have hz : (∑ i : {i // ¬p i}, f i) = 0 := sum_eq_zero fun i _ => hf i i.2
  simpa only [hz, add_zero] using Fintype.sum_subtype_add_sum_subtype p f

theorem step_sub_zero (G : Graph V) (p : V → Prop) [DecidablePred p]
    (x : Weights V) (hz : ∀ i, ¬p i → x i = 0) (i : {i // p i}) :
    step (induced G p) (fun j => x j) i = step G x i := by
  exact sum_sub_zero p (fun j => bit (G i j) * x j) fun j hj => by rw [hz j hj, mul_zero]

def shift (x d : Weights V) (t : ℝ) : Weights V := fun i => x i + t * d i

theorem step_shift (G : Graph V) (x d : Weights V) (t : ℝ) (i : V) :
    step G (shift x d t) i = step G x i + t * step G d i := by
  unfold step shift
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem pair_shift (G : Graph V) (x d : Weights V) (t : ℝ) :
    pair (shift x d t) (step (blank G) (shift x d t)) =
    pair x (step (blank G) x) + 2 * t * pair d (step (blank G) x) +
    t^2 * pair d (step (blank G) d) := by
  have h : pair x (step (blank G) d) = pair d (step (blank G) x) := by
    rw [transpose, back_blank]
  rw [show 2 * t * pair d (step (blank G) x) =
      t * pair d (step (blank G) x) + t * pair x (step (blank G) d) by rw [h]; ring]
  unfold pair
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [step_shift]
  unfold shift
  ring

def unitVec (i : V) : Weights V := fun j => bit (i = j)

theorem pair_unitVec (i : V) (y : Weights V) : pair (unitVec i) y = y i := by
  classical
  unfold pair unitVec bit
  simp [ite_mul]


end Moments
end

noncomputable section
open Finset
namespace Moments

variable {V : Type*} [Fintype V]

def energy (G : Graph V) (x : Weights V) : ℝ :=
  pair x (step (blank G) x)

structure Feasible (G : Graph V) (x : Weights V) : Prop where
  nn : 0 ≤ x
  load : ∀ i, 1 ≤ step G x i

structure Minimum (G : Graph V) (x : Weights V) : Prop extends Feasible G x where
  minimal : ∀ y, Feasible G y → energy G x ≤ energy G y

theorem continuous_energy (G : Graph V) : Continuous (energy G) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_step _ i)

omit [Fintype V] in
def clamp (x : Weights V) : Weights V := fun i => min (x i) 1

omit [Fintype V] in
theorem clamp_nn {x : Weights V} (hx : 0 ≤ x) : 0 ≤ clamp x :=
  fun i => le_min (hx i) zero_le_one

variable {G : Graph V} {x : Weights V}

theorem Feasible.clamped (h : Feasible G x) : Feasible G (clamp x) := by
  refine ⟨clamp_nn h.nn,fun i => ?_⟩
  by_cases full : ∃ j, G i j ∧ 1 ≤ x j
  · obtain ⟨j,e,hj⟩ := full
    calc
      (1:ℝ) = bit (G i j) * clamp x j := by rw [bit_of_true e, one_mul]; exact (min_eq_right hj).symm
      _ ≤ _ := single_le_sum (f := fun k => bit (G i k) * clamp x k)
          (fun k _ => mul_nonneg (bit_nonneg _) (clamp_nn h.nn k)) (mem_univ j)
  · apply (h.load i).trans
    apply le_of_eq
    apply sum_congr rfl
    intro j _
    by_cases e : G i j
    · have hj : x j ≤ 1 := le_of_not_ge fun v => full ⟨j,e,v⟩
      simp only [clamp,min_eq_left hj]
    · simp [bit_of_false e]

theorem energy_mono (G : Graph V) {x y : Weights V} (hx : 0 ≤ x) (hxy : x ≤ y) :
    energy G x ≤ energy G y := by
  apply le_trans (pair_mono hx (step_mono _ hxy))
  rw [pair_symm,energy,pair_symm y]
  exact pair_mono (step_nonneg _ (hx.trans hxy)) hxy

theorem Feasible.exists_min (h : Feasible G x) : ∃ y, Minimum G y := by
  let a : Weights V := fun _ => 1
  let s := Set.Icc 0 a ∩ ⋂ i : V, {y : Weights V | 1 ≤ step G y i}
  have hc : IsCompact s := isCompact_Icc.inter_right
    (isClosed_iInter fun i => isClosed_le continuous_const (continuous_step _ i))
  have inside (y : Weights V) (hy : Feasible G y) : clamp y ∈ s :=
    ⟨⟨hy.clamped.nn,fun _ => min_le_right _ _⟩,Set.mem_iInter.mpr hy.clamped.load⟩
  obtain ⟨z,hz,hmin⟩ :=
    hc.exists_isMinOn ⟨_,inside _ h⟩ (continuous_energy G).continuousOn
  refine ⟨z, ⟨⟨hz.1.1, Set.mem_iInter.mp hz.2⟩, fun y hy => ?_⟩⟩
  exact (hmin (inside _ hy)).trans (energy_mono G hy.clamped.nn (fun _ => min_le_left _ _))

omit [Fintype V] in
theorem Oriented.loopless (h : Oriented G) (i : V) : ¬G i i :=
  fun a => h.asymm a a

theorem Oriented.self_le (h : Oriented G) (hx : 0 ≤ x) (i : V) :
    x i ≤ step (blank G) x i := by
  have a : blank G i i := ⟨h.loopless i,h.loopless i⟩
  calc
    x i = bit (blank G i i) * x i := by rw [bit_of_true a,one_mul]
    _ ≤ _ := single_le_sum (f := fun j => bit (blank G i j) * x j)
      (fun j _ => mul_nonneg (bit_nonneg _) (hx j)) (mem_univ i)

theorem Oriented.energy_pos [Nonempty V] (h : Oriented G) (hp : ∀ i, 0 < x i) :
    0 < energy G x :=
  sum_pos (fun i _ => mul_pos (hp i) ((hp i).trans_le
    (h.self_le (fun j => (hp j).le) i))) univ_nonempty

end Moments
end

noncomputable section
open Finset
namespace Moments

variable {V : Type*} [Fintype V]

open Filter Topology

theorem one_sided {v w : ℝ} (h : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 ≤ v*t + w*t^2) :
    0 ≤ v := by
  by_contra! hv
  have e : Continuous (fun t : ℝ => v + w*t) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have f : ∀ᶠ t : ℝ in 𝓝 0, v + w*t < 0 :=
    e.continuousAt.eventually_lt continuousAt_const (by simpa using hv)
  obtain ⟨t,⟨a,b⟩,c⟩ :=
    ((h.and (f.filter_mono nhdsWithin_le_nhds)).and eventually_mem_nhdsWithin).exists
  change 0 < t at c
  nlinarith [mul_neg_of_neg_of_pos b c]

variable {G : Graph V} {x : Weights V}

theorem Minimum.firstOrder (h : Minimum G x) (hp : ∀ i, 0 < x i)
    (d : Weights V) (hd : ∀ i, step G x i = 1 → 0 ≤ step G d i) :
    0 ≤ pair d (step (blank G) x) := by
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < shift x d t i := by
    apply eventually_all.mpr
    intro i
    have e : Continuous fun t => shift x d t i :=
      continuous_const.add (continuous_id.mul continuous_const)
    exact continuousAt_const.eventually_lt e.continuousAt (by simpa [shift] using hp i)
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ∀ i, 1 ≤ step G (shift x d t) i := by
    apply eventually_all.mpr
    intro i
    rcases (h.load i).eq_or_lt with he|hl
    · filter_upwards [eventually_mem_nhdsWithin] with t ht
      change 0 < t at ht
      rw [step_shift, ← he]
      exact le_add_of_nonneg_right (mul_nonneg ht.le (hd i he.symm))
    · have e : Continuous fun t => step G (shift x d t) i := by
        simp_rw [step_shift]
        exact continuous_const.add (continuous_id.mul continuous_const)
      have f : ∀ᶠ t : ℝ in 𝓝 0, 1 < step G (shift x d t) i :=
        continuousAt_const.eventually_lt e.continuousAt (by simpa [step_shift] using hl)
      exact (f.filter_mono nhdsWithin_le_nhds).mono fun _ a => a.le
  have v : 0 ≤ 2 * pair d (step (blank G) x) := by
    apply one_sided (w := energy G d)
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds,h2] with t ht hd'
    have f := h.minimal (shift x d t) ⟨fun i => (ht i).le,hd'⟩
    unfold energy at f ⊢
    rw [pair_shift] at f
    linarith
  linarith

theorem Minimum.has_tight [Nonempty V] (h : Minimum G x) (og : Oriented G)
    (hp : ∀ i, 0 < x i) : ∃ i, step G x i = 1 := by
  by_contra! hn
  have v := h.firstOrder hp (-x) (fun i a => (hn i a).elim)
  have e := og.energy_pos hp
  simp [pair,energy] at e v
  linarith

theorem step_scale (G : Graph V) (x : Weights V) (t : ℝ) (i : V) :
    step G (fun j => t * x j) i = t * step G x i := by
  unfold step
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem step_sub (G : Graph V) (x y : Weights V) (i : V) :
    step G (x-y) i = step G x i - step G y i := by
  simp [step, mul_sub, sum_sub_distrib]

theorem pair_sub (x y z : Weights V) : pair (x-y) z = pair x z - pair y z := by
  simp [pair, sub_mul, sum_sub_distrib]

theorem pair_scale (x y : Weights V) (t : ℝ) :
    pair (fun i => t * x i) y = t * pair x y := by
  simp [pair,mul_sum,mul_assoc]

theorem pair_zero (x : Weights V) (h : pair x x ≤ 0) : x = 0 := by
  funext i
  have v : x i * x i ≤ 0 := (single_le_sum (f := fun j => x j * x j)
    (fun j _ => mul_self_nonneg _) (mem_univ i)).trans h
  exact mul_self_eq_zero.mp (v.antisymm (mul_self_nonneg _))

end Moments
end

noncomputable section
open Finset
namespace Moments

variable {V : Type*} [Fintype V]

open Filter Topology

def residual (G : Graph V) (x p : Weights V) : Weights V :=
  step (back G) p - step (blank G) x

/-- Only tight rows can carry a multiplier. The box constraint is a way of
    obtaining compactness. Its upper faces are harmless by nonnegativity. -/
def cap (G : Graph V) (x : Weights V) : Weights V :=
  fun i => bit (step G x i = 1) * total x

def distSq (G : Graph V) (x p : Weights V) : ℝ :=
  pair (residual G x p) (residual G x p)

def Closest (G : Graph V) (x p : Weights V) : Prop :=
  p ∈ Set.Icc 0 (cap G x) ∧
    ∀ q ∈ Set.Icc 0 (cap G x), distSq G x p ≤ distSq G x q

theorem continuous_distSq (G : Graph V) (x : Weights V) :
    Continuous (distSq G x) := by
  have h (i : V) : Continuous fun p => residual G x p i :=
    (continuous_step _ i).sub continuous_const
  exact continuous_finsetSum _ fun i _ => (h i).mul (h i)

theorem closest_exists (G : Graph V) {x : Weights V} (hx : 0 ≤ x) :
    ∃ p, Closest G x p := by
  have h0 : 0 ≤ cap G x := fun _ => mul_nonneg (bit_nonneg _)
    (sum_nonneg fun i _ => hx i)
  obtain ⟨p,h,hp⟩ := isCompact_Icc.exists_isMinOn ⟨0,le_rfl,h0⟩
    (continuous_distSq G x).continuousOn
  exact ⟨p,h,fun _ hq => hp hq⟩

theorem distSq_shift (G : Graph V) (x p d : Weights V) (t : ℝ) :
    distSq G x (shift p d t) = distSq G x p +
      2 * t * pair d (step G (residual G x p)) +
      t^2 * pair (step (back G) d) (step (back G) d) := by
  rw [transpose]
  unfold distSq pair residual
  simp only [mul_sum, ← sum_add_distrib, Pi.sub_apply, step_shift]
  apply sum_congr rfl
  intro i _
  ring

variable {G : Graph V} {x p : Weights V}

theorem Closest.dir (h : Closest G x p) (d : Weights V)
    (hd : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), shift p d t ∈ Set.Icc 0 (cap G x)) :
    0 ≤ pair d (step G (residual G x p)) := by
  have a : 0 ≤ 2 * pair d (step G (residual G x p)) := by
    apply one_sided (w := pair (step (back G) d) (step (back G) d))
    filter_upwards [hd] with t ht
    have b := h.2 _ ht
    rw [distSq_shift] at b
    linarith
  linarith

theorem Closest.more (h : Closest G x p) (i : V) (hi : p i < cap G x i) :
    0 ≤ step G (residual G x p) i := by
  rw [← pair_unitVec i (step G (residual G x p))]
  apply h.dir
  have a := eventually_lt_nhds (sub_pos.mpr hi)
  filter_upwards [a.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with t ht ht'
  change 0 < t at ht'
  refine ⟨fun j => ?_,fun j => ?_⟩
  · exact (h.1.1 j).trans (le_add_of_nonneg_right (mul_nonneg ht'.le (bit_nonneg _)))
  · by_cases e : i = j
    · subst j
      simp [shift,unitVec]
      linarith
    · simpa [shift,unitVec,e] using h.1.2 j

theorem Closest.less (h : Closest G x p) (i : V) (hi : 0 < p i) :
    step G (residual G x p) i ≤ 0 := by
  have f : 0 ≤ pair (-unitVec i) (step G (residual G x p)) := by
    apply h.dir
    filter_upwards [(eventually_lt_nhds hi).filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin] with t ht ht'
    change 0 < t at ht'
    refine ⟨fun j => ?_,fun j => ?_⟩
    · by_cases e : i = j
      · subst j
        simp [shift,unitVec]
        linarith
      · simpa [shift,unitVec,e] using h.1.1 j
    · exact le_trans (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos ht'.le (neg_nonpos.mpr (bit_nonneg _)))) (h.1.2 j)
  have eq (y : Weights V) : pair (-unitVec i) y = -y i := by
    rw [← pair_unitVec i y]
    simp [pair]
  rwa [eq,neg_nonneg] at f

theorem step_le_total (G : Graph V) (hx : 0 ≤ x) (i : V) :
    step G x i ≤ total x := by
  apply sum_le_sum
  intro j _
  by_cases e : G i j
  · simp [e]
  · simpa [e] using (show (0:ℝ) ≤ x j from hx j)

theorem Closest.support (h : Closest G x p) (i : V) (hi : 0 < p i) :
    step G x i = 1 := by
  by_contra hv
  have a := hi.trans_le (h.1.2 i)
  simp [cap,hv] at a

theorem Closest.dual (h : Closest G x p) (hx : 0 ≤ x) (i : V) (hi : step G x i = 1) :
    0 ≤ step G (residual G x p) i := by
  rcases (h.1.2 i).eq_or_lt with e|l
  · have a : p i = total x := by simpa [cap,hi] using e
    apply sum_nonneg
    intro j _
    by_cases f : G i j
    · have b : back G j i := f
      rw [bit_of_true f,one_mul]
      apply sub_nonneg.mpr
      calc
        step (blank G) x j ≤ total x := step_le_total _ hx j
        _ = bit (back G j i) * p i := by rw [bit_of_true b,one_mul,a]
        _ ≤ _ := single_le_sum (f := fun k => bit (back G j k) * p k)
          (fun k _ => mul_nonneg (bit_nonneg _) (h.1.1 k)) (mem_univ i)
    · simp [f]
  · exact h.more i l

theorem Closest.orthogonal (h : Closest G x p) :
    pair (residual G x p) (step (back G) p) ≤ 0 := by
  rw [← transpose]
  apply sum_nonpos
  intro i _
  rcases (show 0 ≤ p i from h.1.1 i).eq_or_lt with e|a
  · rw [← e,zero_mul]
  · exact mul_nonpos_of_nonneg_of_nonpos a.le (h.less i a)

theorem Closest.exact (h : Closest G x p) (hm : Minimum G x) (hp : ∀ i, 0 < x i) :
    step (back G) p = step (blank G) x := by
  apply sub_eq_zero.mp
  apply pair_zero
  change pair (residual G x p) (residual G x p) ≤ 0
  conv_lhs => lhs; unfold residual
  rw [pair_sub,pair_symm (step (back G) p),pair_symm (step (blank G) x)]
  exact sub_nonpos.mpr (h.orthogonal.trans (hm.firstOrder hp _ (h.dual hm.nn)))

structure Balanced (G : Graph V) (x p : Weights V) : Prop extends Feasible G x where
  positive : ∀ i, 0 < x i
  nonneg : 0 ≤ p
  support : ∀ i, 0 < p i → step G x i = 1
  balance : step (back G) p = step (blank G) x

theorem Minimum.multipliers (h : Minimum G x) (hp : ∀ i, 0 < x i) :
    ∃ p, Balanced G x p := by
  obtain ⟨p,hp'⟩ := closest_exists G h.nn
  exact ⟨p,h.toFeasible,hp,hp'.1.1,hp'.support,hp'.exact h hp⟩

theorem Balanced.mass (h : Balanced G x p) : total p = energy G x := by
  unfold energy
  rw [← h.balance, ← transpose]
  apply sum_congr rfl
  intro i _
  rcases (show 0 ≤ p i from h.nonneg i).eq_or_lt with he|hp
  · rw [← he,zero_mul]
  · rw [h.support i hp,mul_one]

end Moments
end

/- 2. The two systems of vertex weights -/

noncomputable section
open Finset
namespace Moments

variable {V : Type*} [Fintype V]

/-- Weighted degree bound on every support in this graph. -/
def Sparse (G : Graph V) (b : ℝ) : Prop :=
  ∀ w : Weights V, 0 ≤ w → (∃ i, 0 < w i) →
    ∃ i, 0 < w i ∧ step G w i ≤ b * total w

def restrict (x : Weights V) (S : V → Prop) : Weights V :=
  fun i => bit (S i) * x i

omit [Fintype V] in
theorem restrict_nn {x : Weights V} (hx : 0 ≤ x) (S : V → Prop) : 0 ≤ restrict x S :=
  fun _ => mul_nonneg (bit_nonneg _) (hx _)

omit [Fintype V] in
theorem restrict_pos {x : Weights V} (S : V → Prop) (i : V) :
    0 < restrict x S i ↔ S i ∧ 0 < x i := by
  by_cases hi : S i <;> simp [restrict,hi]

theorem step_pos {G : Graph V} {x : Weights V} {i : V} (h : 0 < step G x i) :
    ∃ j, G i j ∧ 0 < x j := by
  by_contra! hn
  exact h.not_ge (sum_nonpos fun j _ => by
    by_cases e : G i j
    · simpa [e] using hn j e
    · simp [e])

theorem restrict_out (G : Graph V) (x : Weights V) (v : V) :
    total (restrict x (G v)) = step G x v := rfl

theorem step_split (G : Graph V) {x : Weights V} (hx : 0 ≤ x)
    (U R : V → Prop) (v : V) (h : ∀ w, G v w → U w ∨ R w) :
    step G x v ≤ step G (restrict x U) v + total (restrict x R) := by
  unfold total step
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases e : G v j
  · rcases h j e with a|a
    · rw [show restrict x U j = x j by simp [restrict,a]]
      exact le_add_of_nonneg_right (restrict_nn hx R j)
    · rw [show restrict x R j = x j by simp [restrict,a],bit_of_true e, one_mul]
      exact le_add_of_nonneg_left (mul_nonneg zero_le_one (restrict_nn hx U j))
  · rw [bit_of_false e,zero_mul,zero_mul,zero_add]
    exact restrict_nn hx R j

/-- If the common set has positive mass, take an internal vertex.
    A witness handles the empty case. -/
theorem Sparse.cone {G : Graph V} {b : ℝ} (hs : Sparse G b) {x : Weights V}
    (hx : 0 ≤ x) (U R : V → Prop) {a : ℝ}
    (low : ∀ j, U j → 0 < x j → a ≤ step G x j)
    (blocked : ∀ j, U j → ∀ w, G j w → U w ∨ R w)
    (witness : ∃ j, a ≤ step G x j ∧ ∀ w, G j w → U w ∨ R w) :
    a ≤ total (restrict x R) + b * total (restrict x U) := by
  by_cases e : ∃ j, 0 < restrict x U j
  · obtain ⟨i,hi,lim⟩ := hs _ (restrict_nn hx _) e
    obtain ⟨ui,xi⟩ := (restrict_pos _ _).mp hi
    linarith [low i ui xi, step_split G hx U R i (blocked i ui)]
  · obtain ⟨j,hj,hu⟩ := witness
    push Not at e
    have hz : restrict x U = 0 := le_antisymm e (restrict_nn hx U)
    have h := hj.trans (step_split G hx U R j hu)
    simpa [hz,step,total] using h

omit [Fintype V] in
theorem block {G : Graph V} (nt : ¬ Triangle G)
    (i j k : V) (e : G i j) (a : G j k) : G i k ∨ blank G i k := by
  by_cases s : G i k
  · exact Or.inl s
  · exact Or.inr ⟨s,fun b => nt ⟨i,j,k,e,a,b⟩⟩

theorem Sparse.local_bound {G : Graph V} {b : ℝ} (hs : Sparse G b)
    (_o : Oriented G) (nt : ¬ Triangle G) {x : Weights V} (hx : 0 ≤ x)
    {a : ℝ} (low : ∀ j, 0 < x j → a ≤ step G x j)
    (i : V) (hi : 0 < step G x i) :
    a ≤ step (blank G) x i + b * step G x i := by
  obtain ⟨j,e,hj⟩ := step_pos hi
  exact hs.cone hx (G i) (blank G i) (fun j _ => low j)
    (fun j z k => block nt i j k z) ⟨j,low j hj,fun k => block nt i j k e⟩

omit [Fintype V] in
theorem Oriented.reverse {G : Graph V} (h : Oriented G) : Oriented (back G) :=
  ⟨fun _ _ e => h.asymm e⟩

omit [Fintype V] in
theorem Triangle.reverse {G : Graph V} : Triangle (back G) → Triangle G :=
  fun ⟨i,j,k,e,f,g⟩ => ⟨i,k,j,g,f,e⟩

theorem Oriented.partition {G : Graph V} (o : Oriented G) (x : Weights V) (i : V) :
    step G x i + step (back G) x i + step (blank G) x i = total x := by
  unfold total step
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases e : G i j
  · simp [back,blank,e,o.asymm e]
  · by_cases f : G j i <;> simp [back,blank,e,f]

end Moments
end

noncomputable section
open Finset
namespace Moments

variable {V : Type*} [Fintype V]

structure System (G : Graph V) (x p : Weights V) (b : ℝ) : Prop extends Balanced G x p where
  orient : Oriented G
  free : ¬Triangle G
  forward : Sparse G b
  reverse : Sparse (back G) b

variable {G : Graph V} {x p : Weights V} {b : ℝ}

theorem System.forward_bound (h : System G x p b) (i : V) :
    1 ≤ step (blank G) x i + b * step G x i :=
  h.forward.local_bound h.orient h.free h.nn (fun j _ => h.load j)
    i (zero_lt_one.trans_le (h.load i))

theorem System.t_pos (h : System G x p b) (i : V) :
    0 < step (back G) p i := by
  rw [h.balance]
  exact (h.positive i).trans_le (h.orient.self_le h.nn i)

theorem System.reverse_load (h : System G x p b) (i : V) (hi : 0 < p i) :
    1 - b ≤ step (back G) p i := by
  rw [h.balance]
  have a := h.forward_bound i
  rw [h.support i hi] at a
  linarith

theorem System.reverse_bound (h : System G x p b) (i : V) :
    1 - b ≤ step (blank G) p i + b * step (back G) p i := by
  have e := h.reverse.local_bound h.orient.reverse (mt Triangle.reverse h.free) h.nonneg
    h.reverse_load i (h.t_pos i)
  have z : blank (back G) = blank G := back_blank G
  rwa [z] at e

end Moments
end

noncomputable section
open Finset
namespace Moments

variable {V : Type*} [Fintype V]

omit [Fintype V] in
theorem Oriented.induce {G : Graph V} (o : Oriented G) (P : V → Prop) :
    Oriented (induced G P) := ⟨fun _ _ h => o.asymm h⟩

omit [Fintype V] in
theorem Triangle.lift {G : Graph V} {P : V → Prop} :
    Triangle (induced G P) → Triangle G :=
  fun ⟨i,j,k,a,b,c⟩ => ⟨i.val,j.val,k.val,a,b,c⟩

theorem Sparse.induce {G : Graph V} {b : ℝ} (s : Sparse G b)
    (P : V → Prop) [DecidablePred P] : Sparse (induced G P) b := by
  intro w hw hn
  let x : Weights V := fun i => if h : P i then w ⟨i,h⟩ else 0
  have eq (i : {i // P i}) : x i = w i := by simp [x,i.2]
  have hz (i : V) (hi : ¬P i) : x i = 0 := by simp [x,hi]
  have hx : 0 ≤ x := by
    intro i
    change 0 ≤ x i
    by_cases h : P i
    · rw [eq ⟨i,h⟩]
      exact hw _
    · rw [hz i h]
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,hj,hk⟩ := s _ hx ⟨i.val, by rwa [eq i]⟩
  have a : P j := by
    by_contra v
    exact hj.ne' (hz _ v)
  let J : {i // P i} := ⟨j,a⟩
  have t := sum_sub_zero P x hz
  have e := step_sub_zero G P x hz J
  simp_rw [eq] at t e
  refine ⟨J,by rw [← eq J]; exact hj,?_⟩
  unfold total
  rw [e,t]
  exact hk

theorem energy_sub_zero (G : Graph V) (P : V → Prop) [DecidablePred P]
    (x : Weights V) (hz : ∀ i, ¬P i → x i = 0) :
    energy (induced G P) (fun i => x i) = energy G x := by
  change pair (fun i : {i // P i} => x i) (step (induced (blank G) P) (fun j => x j)) = _
  unfold energy pair
  simp_rw [step_sub_zero _ P x hz]
  exact sum_sub_zero P (fun j => x j * step (blank G) x j)
    (fun j hj => by rw [hz j hj,zero_mul])

/-- The typed inequalities only need to be contradicted at a strictly positive
    minimum. Restriction to a support is followed by a new minimization. -/
def Exclusion (b K : ℝ) : Prop :=
  ∀ {W : Type} [Fintype W] [Nonempty W] {G : Graph W} {x p : Weights W},
    System G x p b → total p ≤ K → False

theorem Exclusion.minimum {b K : ℝ} (hs : Exclusion b K)
    (n : ℕ) {W : Type} [Fintype W] [Nonempty W] {G : Graph W}
    (sz : Fintype.card W ≤ n) (o : Oriented G) (nt : ¬ Triangle G)
    (f : Sparse G b) (r : Sparse (back G) b)
    {y : Weights W} (hy : Feasible G y) : K < energy G y := by
  classical
  induction n generalizing W with
  | zero => exact (Fintype.card_pos.not_ge sz).elim
  | succ n ih =>
    obtain ⟨x,hx⟩ := hy.exists_min
    apply lt_of_lt_of_le _ (hx.minimal _ hy)
    by_cases hp : ∀ i, 0 < x i
    · obtain ⟨p,h⟩ := hx.multipliers hp
      exact lt_of_not_ge fun hn => hs ⟨h,o,nt,f,r⟩ (h.mass.trans_le hn)
    · push Not at hp
      obtain ⟨i,hi⟩ := hp
      let P := fun j => 0 < x j
      have hz (j) (a : ¬ P j) : x j = 0 := le_antisymm (not_lt.mp a) (hx.nn j)
      obtain ⟨k,_,hk⟩ := step_pos (zero_lt_one.trans_le (hx.load i))
      have : Nonempty {j // P j} := ⟨⟨k,hk⟩⟩
      have small := (Fintype.card_subtype_lt (p := P) (x := i) (not_lt.mpr hi)).trans_le sz
      have a : Feasible (induced G P) (fun j => x j) := by
        refine ⟨fun j => hx.nn j,fun j => ?_⟩
        rw [step_sub_zero G P x hz j]
        exact hx.load j
      rw [← energy_sub_zero G P x hz]
      exact ih (Nat.lt_succ_iff.mp small) (o.induce P) (mt Triangle.lift nt)
        (f.induce P) (r.induce P) a

end Moments
end

/- 3. Integer scores and four-position identities -/

namespace Moments

inductive Arc
  | gap | plus | minus
  deriving DecidableEq, Repr

open Arc

def Arc.flip : Arc → Arc
  | gap => gap
  | plus => minus
  | minus => plus

structure Stem where
  p : Bool
  q : Bool
  a : Arc
  deriving DecidableEq, Repr

structure Leaf where
  r : Bool
  b : Arc
  d : Arc
  deriving DecidableEq, Repr

structure Rule where
  degree : Int
  balance : Int
  cap : Nat
  reverse : Nat
  two : Nat
  three : Nat

def Rule.load (l : Rule) (s : Stem) : Int :=
  if s.p then l.degree else l.degree.toNat

def Rule.pairWt (l : Rule) (s : Stem) : Nat :=
  if s.a = plus then l.two else 0

def Rule.triWt (l : Rule) (j : Leaf) : Nat :=
  if j.b = plus ∧ j.d = plus then l.three else 0

/-- All constants in the score have been multiplied by twenty. -/
def Rule.base (l : Rule) (s : Stem) (j : Leaf) : Int :=
  50 * (l.cap : Int) - 20 * l.load s - 13 * (l.reverse : Int) -
    20 * ((l.pairWt s : Int) + (l.triWt j : Int))

def cone2 (e f : Arc) : Int :=
  if e = minus ∨ f = minus then 0 else if e = plus ∧ f = plus then 7 else 20

def cone3 (e f m : Arc) : Int :=
  if e = minus ∨ f = minus ∨ m = minus then 0
  else if e = plus ∧ f = plus ∧ m = plus then 7 else 20

def Rule.extra (l : Rule) (s : Stem) (j k : Leaf) (m : Arc) : Int :=
  if k.r then
    -20 * (l.cap : Int) +
      (if k.b = minus then 20 * l.balance + 7 * (l.reverse : Int)
       else if k.b = gap then 20 * (l.reverse : Int) else 0)
  else
    (if k.b = plus then 20 * l.load s else if k.b = gap then -20 * l.balance else 0) +
    (l.pairWt s : Int) * cone2 k.b k.d + (l.triWt j : Int) * cone3 k.b k.d m

abbrev Rules := Stem → Leaf → Rule
abbrev Squares := Stem → List (Leaf → Int)
abbrev Gram := Stem → Leaf → Leaf → Int
abbrev Q4 := Stem → Leaf → Leaf → Arc → Int

def dotRows (j k : Leaf) : List (Leaf → Int) → Int
  | [] => 0
  | f :: t => f j * f k + dotRows j k t

def gram (r : Squares) : Gram := fun s j k => dotRows j k (r s)

def cycleOK (a b c : Arc) : Bool :=
  !(a == plus && b == minus && c == plus || a == minus && b == plus && c == minus)

def valid3 (s : Stem) (j : Leaf) : Bool := cycleOK s.a j.b j.d

def valid4 (s : Stem) (j k : Leaf) (m : Arc) : Bool :=
  valid3 s j && valid3 s k && cycleOK j.b k.b m && cycleOK j.d k.d m

def swap4 (f : Q4) : Q4 := fun s j k m =>
  f ⟨s.q,s.p,s.a.flip⟩ ⟨j.r,j.d,j.b⟩ ⟨k.r,k.d,k.b⟩ m

def rot4 (f : Q4) : Q4 := fun s j k m =>
  f ⟨s.q,j.r,j.d⟩ ⟨s.p,s.a.flip,j.b.flip⟩ ⟨k.r,k.d,m⟩ k.b

/-- Rotation of all four positions. -/
def roll (f : Q4) : Q4 := fun s j k m =>
  f ⟨s.q,j.r,j.d⟩ ⟨k.r,k.d,m⟩ ⟨s.p,s.a.flip,j.b.flip⟩ k.b.flip

def sym4 (f : Q4) : Q4 :=
  let h : Q4 := fun s j k m => f s j k m + swap4 f s j k m
  let g : Q4 := fun s j k m => h s j k m + rot4 h s j k m + rot4 (rot4 h) s j k m
  fun s j k m => g s j k m + roll g s j k m + roll (roll g) s j k m +
    roll (roll (roll g)) s j k m

def Negative4 (f : Q4) : Prop := ∀ s j k m, valid4 s j k m = true → sym4 f s j k m ≤ 0
end Moments

namespace Moments
open Arc

def allA (f : Arc → Bool) : Bool := f gap && f plus && f minus
def allB (f : Bool → Bool) : Bool := f false && f true
def allStem (f : Stem → Bool) : Bool := allB fun p => allB fun q => allA fun a => f ⟨p,q,a⟩
def allLeaf (f : Leaf → Bool) : Bool := allB fun r => allA fun b => allA fun d => f ⟨r,b,d⟩

theorem allA_spec {f : Arc → Bool} (h : allA f = true) (a : Arc) : f a = true := by
  simp only [allA,Bool.and_eq_true] at h
  cases a
  · exact h.1.1
  · exact h.1.2
  · exact h.2

theorem allB_spec {f : Bool → Bool} (h : allB f = true) (b : Bool) : f b = true := by
  simp only [allB,Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

theorem allStem_spec {f : Stem → Bool} (h : allStem f = true) (s : Stem) : f s = true := by
  obtain ⟨p,q,a⟩ := s
  exact allA_spec (allB_spec (allB_spec h p) q) a

theorem allLeaf_spec {f : Leaf → Bool} (h : allLeaf f = true) (s : Leaf) : f s = true := by
  obtain ⟨r,b,d⟩ := s
  exact allA_spec (allA_spec (allB_spec h r) b) d

def tabA {α : Type} (x y z : α) : Arc → α
  | gap => x
  | plus => y
  | minus => z

def tabB {α : Type} (x y : α) : Bool → α
  | false => x
  | true => y

def tabS {α : Type} (f : Bool → Bool → Arc → α) (s : Stem) : α := f s.p s.q s.a
def tabL {α : Type} (f : Bool → Arc → Arc → α) (j : Leaf) : α := f j.r j.b j.d

end Moments

/- 4. Sampling and permutation invariance -/

noncomputable section
open Finset
namespace Moments

variable {V : Type*} [Fintype V]

open Arc

abbrev Draw (V : Type*) := Bool × V

def mass (x p : Weights V) : Weights (Draw V) :=
  fun a => if a.1 then p a.2 else x a.2

omit [Fintype V] in
theorem mass_nn {x p : Weights V} (hx : 0 ≤ x) (hp : 0 ≤ p) :
    0 ≤ mass x p := by
  rintro ⟨z,i⟩
  cases z
  · exact hx i
  · exact hp i

theorem split_types (x p : Weights V) (f : Draw V → ℝ) :
    pair (mass x p) f =
      (∑ i, x i * f (false,i)) + (∑ i, p i * f (true,i)) := by
  unfold pair
  rw [Fintype.sum_prod_type]
  simp [mass,add_comm]

open Classical in
def edge (G : Graph V) (i j : V) : Arc :=
  if G i j then plus else if G j i then minus else gap

variable {G : Graph V}

omit [Fintype V] in
theorem edge_plus {i j : V} : edge G i j = plus ↔ G i j := by
  by_cases e : G i j <;> by_cases a : G j i <;> simp [edge,e,a]

omit [Fintype V] in
theorem edge_minus (o : Oriented G) {i j : V} : edge G i j = minus ↔ G j i := by
  by_cases e : G j i
  · simp [edge,e,o.asymm e]
  · by_cases a : G i j <;> simp [edge,a,e]

omit [Fintype V] in
theorem edge_gap {i j : V} : edge G i j = gap ↔ blank G i j := by
  by_cases e : G j i <;> by_cases a : G i j <;> simp [edge,blank,a,e]

omit [Fintype V] in
theorem edge_flip (o : Oriented G) (i j : V) :
    (edge G i j).flip = edge G j i := by
  by_cases e : G i j
  · simp [edge,e,o.asymm e,Arc.flip]
  · by_cases f : G j i <;> simp [edge,e,f,Arc.flip]

omit [Fintype V] in
theorem edge_ok (o : Oriented G) (nt : ¬Triangle G) (i j k : V) :
    cycleOK (edge G i j) (edge G i k) (edge G j k) = true := by
  have hn : ¬(G i j ∧ G k i ∧ G j k) :=
    fun ⟨e,f,g⟩ => nt ⟨i,j,k,e,g,f⟩
  have hm : ¬(G j i ∧ G i k ∧ G k j) :=
    fun ⟨e,f,g⟩ => nt ⟨j,i,k,e,f,g⟩
  simp [cycleOK,edge_plus,edge_minus o]
  constructor
  · by_cases e : G i j
    · by_cases f : G k i
      · exact Or.inr (fun g => hn ⟨e,f,g⟩)
      · exact Or.inl (Or.inr f)
    · exact Or.inl (Or.inl e)
  · by_cases e : G j i
    · by_cases f : G i k
      · exact Or.inr (fun g => hm ⟨e,f,g⟩)
      · exact Or.inl (Or.inr f)
    · exact Or.inl (Or.inl e)

def stem (G : Graph V) (a b : Draw V) : Stem := ⟨a.1,b.1,edge G a.2 b.2⟩
def leaf (G : Graph V) (a b c : Draw V) : Leaf := ⟨c.1,edge G a.2 c.2,edge G b.2 c.2⟩

def eval4 (G : Graph V) (f : Q4) (a b c d : Draw V) : ℝ :=
  f (stem G a b) (leaf G a b c) (leaf G a b d) (edge G c.2 d.2)

omit [Fintype V] in
theorem draw_valid4 (o : Oriented G) (nt : ¬Triangle G) (a b c d : Draw V) :
    valid4 (stem G a b) (leaf G a b c) (leaf G a b d) (edge G c.2 d.2) = true := by
  simp [valid4,valid3,stem,leaf,edge_ok o nt]

omit [Fintype V] in
theorem eval_swap4 (o : Oriented G) (f : Q4) (a b c d : Draw V) :
    eval4 G (swap4 f) a b c d = eval4 G f b a c d := by
  simp [eval4,swap4,stem,leaf,edge_flip o]

omit [Fintype V] in
theorem eval_rot4 (o : Oriented G) (f : Q4) (a b c d : Draw V) :
    eval4 G (rot4 f) a b c d = eval4 G f b c a d := by
  simp [eval4,rot4,stem,leaf,edge_flip o]

omit [Fintype V] in
theorem eval_roll (o : Oriented G) (f : Q4) (a b c d : Draw V) :
    eval4 G (roll f) a b c d = eval4 G f b c d a := by
  simp [eval4,roll,stem,leaf,edge_flip o]

end Moments
end

noncomputable section
open Finset
namespace Moments

variable {V : Type*} [Fintype V]

theorem interchange (w : Weights V) (f : V → V → ℝ) :
    pair w (fun i => pair w (f i)) = pair w (fun j => pair w (fun i => f i j)) := by
  unfold pair
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem expect_add (w x y : Weights V) :
    pair w (fun i => x i + y i) = pair w x + pair w y := by
  simp [pair,mul_add,sum_add_distrib]

theorem expect_const (w x : Weights V) (c : ℝ) :
    pair w (fun i => c * x i) = c * pair w x := by
  rw [pair_symm,pair_scale,pair_symm]

theorem expect_le {w : Weights V} (hw : 0 ≤ w) (x y : Weights V)
    (h : ∀ i, 0 < w i → x i ≤ y i) : pair w x ≤ pair w y := by
  apply sum_le_sum
  intro i _
  rcases (show 0 ≤ w i from hw i).eq_or_lt with e|a
  · rw [← e,zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left (h i a) a.le

theorem expect_ge {w : Weights V} (hw : 0 ≤ w) (x : Weights V)
    (h : ∀ i, 0 < w i → 0 ≤ x i) : 0 ≤ pair w x := by
  simpa only [pair, mul_zero,sum_const_zero] using expect_le hw (fun _ => 0) x h

theorem expect_nonpos {w x : Weights V} (hw : 0 ≤ w) (h : ∀ i, x i ≤ 0) :
    pair w x ≤ 0 := sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i) (h i)

def avg4 (G : Graph V) (w : Weights (Draw V)) (f : Q4) : ℝ :=
  pair w fun a => pair w fun b => pair w fun c => pair w fun d => eval4 G f a b c d

variable {G : Graph V} (o : Oriented G) (w : Weights (Draw V))

theorem avg4_add (G : Graph V) (w : Weights (Draw V)) (f g : Q4) :
    avg4 G w (fun s j k m => f s j k m + g s j k m) = avg4 G w f + avg4 G w g := by
  simp only [avg4,eval4,Int.cast_add,expect_add]

include o
theorem avg4_swap (f : Q4) : avg4 G w (swap4 f) = avg4 G w f := by
  unfold avg4
  simp_rw [eval_swap4 o]
  exact interchange w (fun a b => pair w fun c => pair w fun d => eval4 G f b a c d)

theorem avg4_rot (f : Q4) : avg4 G w (rot4 f) = avg4 G w f := by
  unfold avg4
  simp_rw [eval_rot4 o]
  rw [interchange w (fun a b => pair w fun c => pair w fun d => eval4 G f b c a d)]
  exact congrArg (pair w) (funext fun b => interchange w
    (fun a c => pair w fun d => eval4 G f b c a d))

theorem avg4_roll (f : Q4) : avg4 G w (roll f) = avg4 G w f := by
  unfold avg4
  simp_rw [eval_roll o]
  rw [interchange w (fun a b => pair w fun c => pair w fun d => eval4 G f b c d a)]
  apply congrArg (pair w)
  funext b
  rw [interchange w (fun a c => pair w fun d => eval4 G f b c d a)]
  exact congrArg (pair w) (funext fun c => interchange w (fun a d => eval4 G f b c d a))

theorem avg4_sym (f : Q4) : avg4 G w (sym4 f) = 24 * avg4 G w f := by
  simp only [sym4,avg4_add,avg4_roll o,avg4_rot o,avg4_swap o]
  ring

end Moments
end

noncomputable section
open Finset
namespace Moments

variable {V : Type*} [Fintype V]

theorem avg4_nonpos {G : Graph V} (o : Oriented G) (nt : ¬Triangle G)
    {w : Weights (Draw V)} (hw : 0 ≤ w) {f : Q4} (h : Negative4 f) : avg4 G w f ≤ 0 := by
  have q : avg4 G w (sym4 f) ≤ 0 := by
    apply expect_nonpos hw
    intro a
    apply expect_nonpos hw
    intro b
    apply expect_nonpos hw
    intro c
    apply expect_nonpos hw
    intro d
    exact Int.cast_nonpos.mpr (h _ _ _ _ (draw_valid4 o nt a b c d))
  rw [avg4_sym o] at q
  linarith

theorem rows_nonnegative (w : Weights V) (j : V → Leaf) (L : List (Leaf → Int)) :
    0 ≤ pair w (fun c => pair w (fun d => (dotRows (j c) (j d) L : ℝ))) := by
  induction L with
  | nil => simp [dotRows,pair]
  | cons f L ih =>
    simp only [dotRows,Int.cast_add,Int.cast_mul,expect_add,expect_const]
    apply add_nonneg _ ih
    have h : (fun c => (f (j c) : ℝ) * pair w (fun d => (f (j d) : ℝ))) =
        (fun c => pair w (fun d => (f (j d) : ℝ)) * (f (j c) : ℝ)) :=
      funext fun _ => mul_comm _ _
    rw [h,expect_const]
    exact mul_self_nonneg _

def linear4 (l : Rules) : Q4 := fun s j k m => (l s j).extra s j k m

end Moments
end

/- 5. Common successors and the integrated linear terms -/

noncomputable section
open Finset
namespace Moments

variable {V : Type*} [Fintype V]

open Arc

def core2 (G : Graph V) (a b i : V) : Prop := G a i ∧ G b i
def core3 (G : Graph V) (a b c i : V) : Prop := G a i ∧ G b i ∧ G c i
def rest2 (G : Graph V) (a b i : V) : Prop := ¬G i a ∧ ¬G i b ∧ ¬core2 G a b i
def rest3 (G : Graph V) (a b c i : V) : Prop := ¬G i a ∧ ¬G i b ∧ ¬G i c ∧ ¬core3 G a b c i

variable {G : Graph V} {x p : Weights V}

omit [Fintype V] in
theorem cone2_eval (o : Oriented G) (a b i : V) :
    (cone2 (edge G a i) (edge G b i) : ℝ) =
    20 * bit (rest2 G a b i) + 7 * bit (core2 G a b i) := by
  unfold cone2
  split_ifs with em ep
  · simp only [edge_minus o] at em
    rcases em with e|e <;> simp [rest2,core2,e,o.asymm e]
  · simp only [edge_minus o,not_or] at em
    simp only [edge_plus] at ep
    norm_num [rest2,core2,ep,em.1,em.2]
  · simp only [edge_minus o,not_or] at em
    simp only [edge_plus] at ep
    norm_num [rest2,core2,ep,em.1,em.2]

omit [Fintype V] in
theorem cone3_eval (o : Oriented G) (a b c i : V) :
    (cone3 (edge G a i) (edge G b i) (edge G c i) : ℝ) =
    20 * bit (rest3 G a b c i) + 7 * bit (core3 G a b c i) := by
  unfold cone3
  split_ifs with em ep
  · simp only [edge_minus o] at em
    rcases em with e|e|e <;> simp [rest3,core3,e,o.asymm e]
  · simp only [edge_minus o,not_or] at em
    simp only [edge_plus] at ep
    norm_num [rest3,core3,ep,em.1,em.2.1,em.2.2]
  · simp only [edge_minus o,not_or] at em
    simp only [edge_plus] at ep
    norm_num [rest3,core3,ep,em.1,em.2.1,em.2.2]

theorem cone_integral (x : Weights V) (U R : V → Prop)
    (h : 1 ≤ total (restrict x R) + 7/20 * total (restrict x U)) :
    (20:ℝ) ≤ ∑ i, x i * (20 * bit (R i) + 7 * bit (U i)) := by
  have e : ∑ i, x i * (20 * bit (R i) + 7 * bit (U i)) =
      20 * total (restrict x R) + 7 * total (restrict x U) := by
    unfold total restrict
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  linarith

theorem System.pair_cone (h : System G x p (7/20)) {a b : V} (e : G a b) :
    (20:ℝ) ≤ ∑ i, x i * (cone2 (edge G a i) (edge G b i) : ℝ) := by
  simp_rw [cone2_eval h.orient]
  apply cone_integral
  apply h.forward.cone h.nn _ _ (fun j _ _ => h.load j)
  · rintro j ⟨aj,bj⟩ i ji
    by_cases l : core2 G a b i
    · exact Or.inl l
    exact Or.inr ⟨fun z => h.free ⟨a,j,i,aj,ji,z⟩,fun z => h.free ⟨b,j,i,bj,ji,z⟩,l⟩
  · refine ⟨b,h.load b,fun i bi => ?_⟩
    by_cases l : core2 G a b i
    · exact Or.inl l
    exact Or.inr ⟨fun z => h.free ⟨a,b,i,e,bi,z⟩,h.orient.asymm bi,l⟩

theorem System.triple_cone (h : System G x p (7/20)) {a b c : V} (e : G a c) (f : G b c) :
    (20:ℝ) ≤ ∑ i, x i * (cone3 (edge G a i) (edge G b i) (edge G c i) : ℝ) := by
  simp_rw [cone3_eval h.orient]
  apply cone_integral
  apply h.forward.cone h.nn _ _ (fun j _ _ => h.load j)
  · rintro j ⟨aj,bj,cj⟩ i ji
    by_cases l : core3 G a b c i
    · exact Or.inl l
    exact Or.inr ⟨fun z => h.free ⟨a,j,i,aj,ji,z⟩,fun z => h.free ⟨b,j,i,bj,ji,z⟩,
      fun z => h.free ⟨c,j,i,cj,ji,z⟩,l⟩
  · refine ⟨c,h.load c,fun i ci => ?_⟩
    by_cases l : core3 G a b c i
    · exact Or.inl l
    exact Or.inr ⟨fun z => h.free ⟨a,c,i,e,ci,z⟩,fun z => h.free ⟨b,c,i,f,ci,z⟩,
      h.orient.asymm ci,l⟩

end Moments
end

noncomputable section
open Finset
namespace Moments

variable {V : Type*} [Fintype V]

open Arc

variable {G : Graph V}

omit [Fintype V] in
theorem x_inc (l : Rule) (s : Stem) (j : Leaf) (a b c i : V) :
    (l.extra s j ⟨false,edge G a i,edge G b i⟩ (edge G c i) : ℝ) =
      (20 * (l.load s : ℝ)) * bit (G a i) +
      (-20 * (l.balance : ℝ)) * bit (blank G a i) +
      (l.pairWt s : ℝ) * (cone2 (edge G a i) (edge G b i) : ℝ) +
      (l.triWt j : ℝ) * (cone3 (edge G a i) (edge G b i) (edge G c i) : ℝ) := by
  rw [← edge_plus (G := G) (i := a) (j := i),← edge_gap (G := G) (i := a) (j := i)]
  cases edge G a i <;> norm_num [Rule.extra,bit]

omit [Fintype V] in
theorem p_inc (o : Oriented G) (l : Rule) (s : Stem) (j : Leaf) (a b c i : V) :
    (l.extra s j ⟨true,edge G a i,edge G b i⟩ (edge G c i) : ℝ) =
      -20 * (l.cap : ℝ) + (20 * (l.balance : ℝ) + 7 * l.reverse) * bit (back G a i) +
        (20 * (l.reverse : ℝ)) * bit (blank G a i) := by
  unfold back
  rw [← edge_minus o (i := a) (j := i),← edge_gap (G := G) (i := a) (j := i)]
  cases edge G a i <;> norm_num [Rule.extra,bit]

theorem expectBit (w : Weights V) (G : Graph V) (i : V) :
    pair w (fun j => bit (G i j)) = step G w i := by
  rw [pair_symm]; rfl

theorem constant_total (w : Weights V) (t : ℝ) :
    pair w (fun _ => t) = t * total w := by
  rw [pair_symm]
  exact (mul_sum ..).symm

def out2 (G : Graph V) (x : Weights V) (a b : V) : ℝ :=
  pair x fun i => (cone2 (edge G a i) (edge G b i) : ℝ)
def out3 (G : Graph V) (x : Weights V) (a b c : V) : ℝ :=
  pair x fun i => (cone3 (edge G a i) (edge G b i) (edge G c i) : ℝ)

def xPart (G : Graph V) (x : Weights V) (l : Rule) (s : Stem) (j : Leaf)
    (a b c : V) : ℝ :=
  20 * (l.load s : ℝ) * step G x a - 20 * l.balance * step (blank G) x a +
    l.pairWt s * out2 G x a b + l.triWt j * out3 G x a b c

def pPart (G : Graph V) (p : Weights V) (l : Rule) (a : V) : ℝ :=
  -20 * (l.cap : ℝ) * total p + (20 * l.balance + 7 * l.reverse) * step (back G) p a +
    20 * l.reverse * step (blank G) p a

theorem x_integral (G : Graph V) (x : Weights V) (l : Rule) (s : Stem)
    (j : Leaf) (a b c : V) :
    pair x (fun i =>
      (l.extra s j ⟨false,edge G a i,edge G b i⟩ (edge G c i) : ℝ)) =
      xPart G x l s j a b c := by
  simp only [x_inc,expect_add,expect_const,expectBit]
  unfold xPart out2 out3
  ring

theorem p_integral (o : Oriented G) (p : Weights V) (l : Rule) (s : Stem)
    (j : Leaf) (a b c : V) :
    pair p (fun i =>
      (l.extra s j ⟨true,edge G a i,edge G b i⟩ (edge G c i) : ℝ)) =
      pPart G p l a := by
  simp only [p_inc o,expect_add,expect_const,expectBit,constant_total]
  unfold pPart
  ring

theorem extra_integral (o : Oriented G) (x p : Weights V) (l : Rules) (a b c : Draw V) :
    pair (mass x p) (fun d => eval4 G (linear4 l) a b c d) =
    xPart G x (l (stem G a b) (leaf G a b c)) (stem G a b) (leaf G a b c) a.2 b.2 c.2 +
    pPart G p (l (stem G a b) (leaf G a b c)) a.2 := by
  rw [split_types]
  exact congrArg₂ (· + ·) (x_integral _ _ _ _ _ _ _ _) (p_integral o _ _ _ _ _ _ _)

end Moments
end

/- 6. Four fixed positions and one new position -/

noncomputable section
open Finset
namespace Moments

variable {V : Type*} [Fintype V]

open Arc
variable {G : Graph V} {x p : Weights V}

theorem System.weighted_load (h : System G x p (7/20)) (l : Rule)
    (a b : Draw V) (ha : 0 < mass x p a) :
    0 ≤ (l.load (stem G a b) : ℝ) * (step G x a.2 - 1) := by
  by_cases e : a.1 = true
  · have t : 0 < p a.2 := by simpa [mass,e] using ha
    simp [h.support _ t]
  · apply mul_nonneg _ (sub_nonneg.mpr (h.load a.2))
    simp [Rule.load,stem,e]

theorem System.weighted_two (h : System G x p (7/20)) (l : Rule) (a b : Draw V) :
    0 ≤ (l.pairWt (stem G a b) : ℝ) * (out2 G x a.2 b.2 - 20) := by
  by_cases e : G a.2 b.2
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr (h.pair_cone e))
  · simp [Rule.pairWt,stem,edge_plus,e]

theorem System.weighted_three (h : System G x p (7/20)) (l : Rule) (a b c : Draw V) :
    0 ≤ (l.triWt (leaf G a b c) : ℝ) * (out3 G x a.2 b.2 c.2 - 20) := by
  by_cases e : G a.2 c.2 ∧ G b.2 c.2
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr (h.triple_cone e.1 e.2))
  · simp [Rule.triWt,leaf,edge_plus,e]

theorem System.weighted_cut (h : System G x p (7/20)) (l : Rule) (i : V) :
    0 ≤ (l.reverse : ℝ) * (20 * step (blank G) p i + 7 * step (back G) p i - 13) :=
  mul_nonneg (by positivity) (by linarith only [h.reverse_bound i])

end Moments
end

namespace Moments
namespace Fifth
open Arc

structure Frame where
  s : Stem
  j : Leaf
  k : Leaf
  m : Arc
  deriving Repr

structure Tip where
  l : Leaf
  n : Arc
  o : Arc
  deriving Repr

structure Word where
  r : Frame
  t : Tip
  deriving Repr

abbrev Score := Word → Int

def Frame.ok (r : Frame) : Bool := valid4 r.s r.j r.k r.m

def Word.ok (v : Word) : Bool :=
  v.r.ok && valid3 v.r.s v.t.l &&
  cycleOK v.r.j.b v.t.l.b v.t.n && cycleOK v.r.j.d v.t.l.d v.t.n &&
  cycleOK v.r.k.b v.t.l.b v.t.o && cycleOK v.r.k.d v.t.l.d v.t.o &&
  cycleOK v.r.m v.t.n v.t.o

/-- Rotate the first two, three, four or five positions one place left. -/
def Frame.x2 (r : Frame) : Frame :=
  ⟨⟨r.s.q,r.s.p,r.s.a.flip⟩, ⟨r.j.r,r.j.d,r.j.b⟩, ⟨r.k.r,r.k.d,r.k.b⟩, r.m⟩

def Frame.x3 (r : Frame) : Frame :=
  ⟨⟨r.s.q,r.j.r,r.j.d⟩, ⟨r.s.p,r.s.a.flip,r.j.b.flip⟩, ⟨r.k.r,r.k.d,r.m⟩, r.k.b⟩

def Frame.x4 (r : Frame) : Frame :=
  ⟨⟨r.s.q,r.j.r,r.j.d⟩, ⟨r.k.r,r.k.d,r.m⟩, ⟨r.s.p,r.s.a.flip,r.j.b.flip⟩, r.k.b.flip⟩

def x2 (v : Word) : Word :=
  ⟨v.r.x2, ⟨⟨v.t.l.r,v.t.l.d,v.t.l.b⟩,v.t.n,v.t.o⟩⟩

def x3 (v : Word) : Word :=
  ⟨v.r.x3, ⟨⟨v.t.l.r,v.t.l.d,v.t.n⟩,v.t.l.b,v.t.o⟩⟩

def x4 (v : Word) : Word :=
  ⟨v.r.x4, ⟨⟨v.t.l.r,v.t.l.d,v.t.n⟩,v.t.o,v.t.l.b⟩⟩

def x5 (v : Word) : Word :=
  ⟨⟨⟨v.r.s.q,v.r.j.r,v.r.j.d⟩, ⟨v.r.k.r,v.r.k.d,v.r.m⟩, ⟨v.t.l.r,v.t.l.d,v.t.n⟩, v.t.o⟩,
    ⟨⟨v.r.s.p,v.r.s.a.flip,v.r.j.b.flip⟩,v.r.k.b.flip,v.t.l.b.flip⟩⟩

def S2 (f : Score) (v : Word) : Int := f v + f (x2 v)
def S3 (f : Score) (v : Word) : Int :=
  S2 f v + S2 f (x3 v) + S2 f (x3 (x3 v))
def S4 (f : Score) (v : Word) : Int :=
  S3 f v + S3 f (x4 v) + S3 f (x4 (x4 v)) + S3 f (x4 (x4 (x4 v)))
def S5 (f : Score) (v : Word) : Int :=
  S4 f v + S4 f (x5 v) + S4 f (x5 (x5 v)) + S4 f (x5 (x5 (x5 v))) +
    S4 f (x5 (x5 (x5 (x5 v))))

def Negative (f : Score) : Prop :=
  ∀ v, v.ok = true → S5 f v ≤ 0

def overTip (f : Tip → Bool) : Bool :=
  allLeaf fun l => allA fun n => allA fun o => f ⟨l,n,o⟩

def overFrame (f : Frame → Bool) (s : Stem) (j : Leaf) : Bool :=
  allLeaf fun k => allA fun m => f ⟨s,j,k,m⟩

theorem overTip_spec {f : Tip → Bool} (h : overTip f = true) (t : Tip) :
    f t = true := allA_spec (allA_spec (allLeaf_spec h t.l) t.n) t.o

theorem overFrame_spec {f : Frame → Bool} (h : ∀ s j, overFrame f s j = true) (r : Frame) :
    f r = true := allA_spec (allLeaf_spec (h r.s r.j) r.k) r.m

theorem flip_flip (a : Arc) : a.flip.flip = a := by cases a <;> rfl

def accepts (f : Score) (r : Frame) : Prop :=
  ∀ t : Tip, (Word.mk r t).ok = true → S5 f ⟨r,t⟩ ≤ 0

def appears (a : Frame → Bool) (r : Frame) : Bool :=
  let X (s : Frame) := a s || a s.x2
  let Y (s : Frame) := X s || X s.x3 || X s.x3.x3
  Y r || Y r.x4 || Y r.x4.x4 || Y r.x4.x4.x4

theorem appears_spec {a : Frame → Bool} {P : Frame → Prop}
    (dec : ∀ s, a s = true → P s)
    (swap : ∀ s, P s.x2 → P s)
    (tri : ∀ s, P s.x3 → P s)
    (quad : ∀ s, P s.x4 → P s)
    (s : Frame) (h : appears a s = true) : P s := by
  let X (s : Frame) := a s || a s.x2
  let Y (s : Frame) := X s || X s.x3 || X s.x3.x3
  have hx (r) (e : X r = true) : P r := by
    rcases Bool.or_eq_true_iff.mp e with v|v
    · exact dec _ v
    · exact swap r (dec _ v)
  have hy (r) (e : Y r = true) : P r := by
    simp only [Y,Bool.or_eq_true] at e
    rcases e with (v|v)|v
    · exact hx r v
    · exact tri _ (hx _ v)
    · exact tri _ (tri _ (hx _ v))
  change (Y s || Y s.x4 || Y s.x4.x4 || Y s.x4.x4.x4) = true at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((v|v)|v)|v
  · exact hy s v
  · exact quad _ (hy _ v)
  · exact quad _ (quad _ (hy _ v))
  · exact quad _ (quad _ (quad _ (hy _ v)))

end Fifth
end Moments

namespace Moments.Fifth
open Arc
set_option maxRecDepth 11000
set_option maxHeartbeats 15000000

theorem sym_x2 (f : Score) (v : Word) : S5 f (x2 v) = S5 f v := by
  obtain ⟨⟨⟨x,y,a⟩,⟨z,b,c⟩,⟨t,d,e⟩,m⟩,⟨⟨p,g,h⟩,u,w⟩⟩ := v
  simp only [S5,S4,S3,S2,x5,x4,x3,x2,Frame.x2,Frame.x3,Frame.x4,flip_flip]
  ac_rfl

theorem sym_x3 (f : Score) (v : Word) : S5 f (x3 v) = S5 f v := by
  obtain ⟨⟨⟨x,y,a⟩,⟨z,b,c⟩,⟨t,d,e⟩,m⟩,⟨⟨p,g,h⟩,u,w⟩⟩ := v
  simp only [S5,S4,S3,S2,x5,x4,x3,x2,Frame.x2,Frame.x3,Frame.x4,flip_flip]
  ac_rfl

theorem sym_x4 (f : Score) (v : Word) : S5 f (x4 v) = S5 f v := by
  obtain ⟨⟨⟨x,y,a⟩,⟨z,b,c⟩,⟨t,d,e⟩,m⟩,⟨⟨p,g,h⟩,u,w⟩⟩ := v
  simp only [S5,S4,S3,S2,x5,x4,x3,x2,Frame.x2,Frame.x3,Frame.x4,flip_flip]
  ac_rfl

end Moments.Fifth

namespace Moments.Fifth
open Arc

theorem cyc_swap (a b c : Arc) :
    cycleOK a.flip c b = cycleOK a b c := by cases a <;> cases b <;> cases c <;> rfl

theorem cyc_rot (a b c : Arc) :
    cycleOK c a.flip b.flip = cycleOK a b c := by cases a <;> cases b <;> cases c <;> rfl

theorem ok2 (v : Word) : (x2 v).ok = v.ok := by
  simp only [x2,Frame.x2,Word.ok,Frame.ok,valid3,valid4,cyc_swap,
    Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]

theorem move2 {f : Score} (r : Frame) (h : accepts f r.x2) : accepts f r := by
  intro t ht
  rw [← sym_x2]
  exact h (x2 ⟨r,t⟩).t ((ok2 _).trans ht)

theorem ok3 (v : Word) : (x3 v).ok = v.ok := by
  simp only [x3,Frame.x3,Word.ok,Frame.ok,valid3,valid4,cyc_swap,cyc_rot,
    Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]

theorem move3 {f : Score} (r : Frame) (h : accepts f r.x3) : accepts f r := by
  intro t ht
  rw [← sym_x3]
  exact h (x3 ⟨r,t⟩).t ((ok3 _).trans ht)

theorem ok4 (v : Word) : (x4 v).ok = v.ok := by
  simp only [x4,Frame.x4,Word.ok,Frame.ok,valid3,valid4,cyc_swap,cyc_rot,
    Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]

theorem move4 {f : Score} (r : Frame) (h : accepts f r.x4) : accepts f r := by
  intro t ht
  rw [← sym_x4]
  exact h (x4 ⟨r,t⟩).t ((ok4 _).trans ht)

def checkAt (f : Score) (r : Frame) : Bool :=
  overTip fun t => !(Word.mk r t).ok || decide (S5 f ⟨r,t⟩ ≤ 0)

def checkFlag (f : Score) (active : Frame → Bool) (r : Frame) : Bool :=
  (!r.ok || appears active r) && (!active r || checkAt f r)

theorem universal {f : Score} {active : Frame → Bool}
    (h : ∀ s j, overFrame (checkFlag f active) s j = true) : Negative f := by
  have all : ∀ r, checkFlag f active r = true := overFrame_spec h
  have accept (r : Frame) (a : active r = true) : accepts f r := by
    have hr := (Bool.and_eq_true_iff.mp (all r)).2
    have hv : checkAt f r = true := by simpa [a] using hr
    intro t ht
    have high := overTip_spec hv t
    simpa [ht] using high
  rintro ⟨r,t⟩ ht
  have ok : r.ok = true := by
    simp only [Word.ok,Bool.and_eq_true] at ht
    exact ht.1.1.1.1.1.1
  have hh : appears active r = true := by
    simpa [ok] using (Bool.and_eq_true_iff.mp (all r)).1
  exact appears_spec accept (move2 (f := f)) move3 move4 r hh t ht

end Moments.Fifth

namespace Moments.Fifth
open Arc

inductive Turn
  | swap | tri | four

def turnR (u : Turn) (r : Frame) : Frame := match u with
  | .swap => r.x2
  | .tri => r.x3
  | .four => r.x4

def turnW (u : Turn) (v : Word) : Word := match u with
  | .swap => x2 v
  | .tri => x3 v
  | .four => x4 v

def permR : List Turn → Frame → Frame
  | [], r => r
  | u :: t, r => permR t (turnR u r)

def permW : List Turn → Word → Word
  | [], v => v
  | u :: t, v => permW t (turnW u v)

def cone1 : Arc → Int
  | plus => 7
  | gap => 20
  | minus => 0

def cone4 (a b c d : Arc) : Int :=
  if a = minus ∨ b = minus ∨ c = minus ∨ d = minus then 0
  else if a = plus ∧ b = plus ∧ c = plus ∧ d = plus then 7 else 20

structure Entry where
  order : List Turn
  l : Rule
  out : Nat
  four : Nat

def Entry.fourWt (e : Entry) (r : Frame) : Nat :=
  if r.k.b = plus ∧ r.k.d = plus ∧ r.m = plus then e.four else 0

def Entry.base (e : Entry) (r : Frame) : Int :=
  e.l.base r.s r.j - 20 * ((e.out : Int) + (e.fourWt r : Int))

def Entry.ext (e : Entry) (v : Word) : Int :=
  e.l.extra v.r.s v.r.j v.t.l v.t.n +
    (if v.t.l.r then 0 else
      (e.out : Int) * cone1 v.t.l.b +
      (e.fourWt v.r : Int) * cone4 v.t.l.b v.t.l.d v.t.n v.t.o)

def rootSum (r : Frame) : List Entry → Int
  | [] => 0
  | e :: t => e.base (permR e.order r) + rootSum r t

def extraSum (v : Word) : List Entry → Int
  | [] => 0
  | e :: t => e.ext (permW e.order v) + extraSum v t

abbrev Data := Frame → List Entry

def rootScore (D : Data) : Q4 :=
  fun s j k m => rootSum ⟨s,j,k,m⟩ (D ⟨s,j,k,m⟩)

def extraScore (D : Data) : Score :=
  fun v => extraSum v (D v.r)

def noneX : Frame :=
  ⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨false,gap,gap⟩,gap⟩

structure Good (D : Data) : Prop where
  root : ∀ r, rootSum r (D r) ≤ 0
  some : rootSum noneX (D noneX) < 0
  fresh : Negative (extraScore D)

end Moments.Fifth

namespace Moments.Fifth
open Arc

/-- The finite cover may name the same representative more than once. Its
    validity is proved from the actual frame stored with each checked entry. -/
abbrev Ticket (f : Score) := {r : Frame // checkAt f r = true}

def named {f : Score} (r : Frame) (a : Option (Ticket f)) : Bool :=
  match a with
  | none => false
  | some x => decide (r.s = x.val.s ∧ r.j = x.val.j ∧ r.k = x.val.k ∧ r.m = x.val.m)

theorem named_spec {f : Score} {r : Frame} {a : Option (Ticket f)}
    (h : named r a = true) : accepts f r := by
  cases a with
  | none => contradiction
  | some x =>
    have eq : r = x.val := by
      obtain ⟨s,j,k,m⟩ := r
      obtain ⟨⟨p,q,u,v⟩,e⟩ := x
      simp only [named,decide_eq_true_eq] at h
      rw [h.1,h.2.1,h.2.2.1,h.2.2.2]
    rw [eq]
    intro t ht
    have h' := overTip_spec x.property t
    simpa [ht] using h'

def finalCheck (D : Data) (a : Frame → Option (Ticket (extraScore D))) (r : Frame) : Bool :=
  (!r.ok || appears (fun u => named u (a u)) r) &&
    decide (rootSum r (D r) ≤ 0)

set_option maxHeartbeats 1800000 in
theorem assemble {D : Data} {a : Frame → Option (Ticket (extraScore D))}
    (h : ∀ s j, overFrame (finalCheck D a) s j = true)
    (hn : rootSum noneX (D noneX) < 0) : Good D := by
  have all := overFrame_spec h
  refine ⟨fun r => of_decide_eq_true (Bool.and_eq_true_iff.mp (all r)).2,hn,?_⟩
  rintro ⟨r,t⟩ ht
  have ok : r.ok = true := by
    simp only [Word.ok,Bool.and_eq_true] at ht
    exact ht.1.1.1.1.1.1
  have main : appears (fun u => named u (a u)) r = true := by
    simpa [ok] using (Bool.and_eq_true_iff.mp (all r)).1
  exact appears_spec (fun _ e => named_spec e) (move2 (f := extraScore D)) move3 move4 r main t ht

end Moments.Fifth

/- 7. The five-position inequalities before substitution of the numerical data -/

noncomputable section
namespace Moments.Fifth
open Arc

open Finset
variable {V : Type*} [Fintype V]

def frame (G : Graph V) (a b c d : Draw V) : Frame :=
  ⟨stem G a b,leaf G a b c,leaf G a b d,edge G c.2 d.2⟩

def word (G : Graph V) (a b c d e : Draw V) : Word :=
  ⟨frame G a b c d,⟨leaf G a b e,edge G c.2 e.2,edge G d.2 e.2⟩⟩

omit [Fintype V] in
theorem valid {G : Graph V} (o : Oriented G) (nt : ¬Triangle G) (a b c d e : Draw V) :
    (word G a b c d e).ok = true := by
  simp [word,frame,Word.ok,Frame.ok,valid4,valid3,leaf,stem,edge_ok o nt]

section Actions
variable {G : Graph V} (o : Oriented G) (a b c d e : Draw V)
include o
omit [Fintype V]

theorem word_x2 : x2 (word G a b c d e) = word G b a c d e := by
  simp [x2,word,frame,stem,leaf,Frame.x2,edge_flip o]

theorem word_x3 : x3 (word G a b c d e) = word G b c a d e := by
  simp [x3,word,frame,stem,leaf,Frame.x3,edge_flip o]

theorem word_x4 : x4 (word G a b c d e) = word G b c d a e := by
  simp [x4,word,frame,stem,leaf,Frame.x4,edge_flip o]

theorem word_x5 : x5 (word G a b c d e) = word G b c d e a := by
  simp [x5,word,frame,stem,leaf,edge_flip o]

end Actions

def eval5 (G : Graph V) (f : Score) (a b c d e : Draw V) : ℝ :=
  f (word G a b c d e)

def avg (G : Graph V) (w : Weights (Draw V)) (f : Score) : ℝ :=
  pair w fun a => pair w fun b => pair w fun c => pair w fun d =>
    pair w fun e => eval5 G f a b c d e


end Moments.Fifth
end

noncomputable section
namespace Moments.Fifth
open Arc

open Finset
variable {V : Type*} [Fintype V]

theorem avg_add (G : Graph V) (w : Weights (Draw V)) (f g : Score) :
    avg G w (fun v => f v + g v) = avg G w f + avg G w g := by
  simp only [avg,eval5,Int.cast_add,expect_add]

variable {G : Graph V} (o : Oriented G) (w : Weights (Draw V))
include o

theorem avg_x2 (f : Score) : avg G w (fun v => f (x2 v)) = avg G w f := by
  have e (a b c d e : Draw V) : eval5 G (fun v => f (x2 v)) a b c d e =
      eval5 G f b a c d e := by
    simp [eval5,word_x2 o]
  unfold avg
  simp_rw [e]
  exact interchange w (fun a b => pair w fun c => pair w fun d => pair w fun e => eval5 G f b a c d e)

theorem avg_x3 (f : Score) : avg G w (fun v => f (x3 v)) = avg G w f := by
  have e (a b c d e : Draw V) : eval5 G (fun v => f (x3 v)) a b c d e =
      eval5 G f b c a d e := by
    simp [eval5,word_x3 o]
  unfold avg
  simp_rw [e]
  rw [interchange w (fun a b => pair w fun c => pair w fun d => pair w fun e => eval5 G f b c a d e)]
  apply congrArg (pair w)
  funext b
  exact interchange w (fun a c => pair w fun d => pair w fun e => eval5 G f b c a d e)

theorem avg_x4 (f : Score) : avg G w (fun v => f (x4 v)) = avg G w f := by
  have e (a b c d e : Draw V) : eval5 G (fun v => f (x4 v)) a b c d e =
      eval5 G f b c d a e := by
    simp [eval5,word_x4 o]
  unfold avg
  simp_rw [e]
  rw [interchange w (fun a b => pair w fun c => pair w fun d => pair w fun e => eval5 G f b c d a e)]
  apply congrArg (pair w)
  funext b
  rw [interchange w (fun a c => pair w fun d => pair w fun e => eval5 G f b c d a e)]
  apply congrArg (pair w)
  funext c
  exact interchange w (fun a d => pair w fun e => eval5 G f b c d a e)

theorem avg_x5 (f : Score) : avg G w (fun v => f (x5 v)) = avg G w f := by
  have e (a b c d e : Draw V) : eval5 G (fun v => f (x5 v)) a b c d e =
      eval5 G f b c d e a := by
    simp [eval5,word_x5 o]
  unfold avg
  simp_rw [e]
  rw [interchange w (fun a b => pair w fun c => pair w fun d => pair w fun e => eval5 G f b c d e a)]
  apply congrArg (pair w)
  funext b
  rw [interchange w (fun a c => pair w fun d => pair w fun e => eval5 G f b c d e a)]
  apply congrArg (pair w)
  funext c
  rw [interchange w (fun a d => pair w fun e => eval5 G f b c d e a)]
  apply congrArg (pair w)
  funext d
  exact interchange w (fun a e => eval5 G f b c d e a)

theorem avg_sym (f : Score) : avg G w (S5 f) = 120 * avg G w f := by
  have a : avg G w (S2 f) = 2 * avg G w f := by
    change avg G w (fun u => f u + f (x2 u)) = _
    rw [avg_add,avg_x2 o]
    ring
  have b : avg G w (S3 f) = 6 * avg G w f := by
    change avg G w (fun u => S2 f u + S2 f (x3 u) + S2 f (x3 (x3 u))) = _
    simp only [avg_add,avg_x3 o,a,
      avg_x3 o w (fun v => S2 f (x3 v))]
    ring
  have c : avg G w (S4 f) = 24 * avg G w f := by
    change avg G w (fun u => S3 f u + S3 f (x4 u) + S3 f (x4 (x4 u)) +
      S3 f (x4 (x4 (x4 u)))) = _
    simp only [avg_add,avg_x4 o,b,
      avg_x4 o w (fun v => S3 f (x4 v)),
      avg_x4 o w (fun v => S3 f (x4 (x4 v)))]
    ring
  change avg G w (fun u => S4 f u + S4 f (x5 u) + S4 f (x5 (x5 u)) +
    S4 f (x5 (x5 (x5 u))) + S4 f (x5 (x5 (x5 (x5 u))))) = _
  simp only [avg_add,avg_x5 o,c,
      avg_x5 o w (fun v => S4 f (x5 v)),
      avg_x5 o w (fun v => S4 f (x5 (x5 v))),
      avg_x5 o w (fun v => S4 f (x5 (x5 (x5 v))))]
  ring

theorem avg_nonpos (nt : ¬Triangle G) (hw : 0 ≤ w) {f : Score} (h : Negative f) :
    avg G w f ≤ 0 := by
  have q : avg G w (S5 f) ≤ 0 := by
    apply expect_nonpos hw
    intro a
    apply expect_nonpos hw
    intro b
    apply expect_nonpos hw
    intro c
    apply expect_nonpos hw
    intro d
    apply expect_nonpos hw
    intro e
    exact Int.cast_nonpos.mpr (h _ (valid o nt a b c d e))
  rw [avg_sym o] at q
  linarith

end Moments.Fifth
end

noncomputable section
namespace Moments.Fifth
open Arc

open Finset
variable {V : Type*} [Fintype V]

def core4 (G : Graph V) (a b c d i : V) : Prop := G a i ∧ G b i ∧ G c i ∧ G d i
def rest4 (G : Graph V) (a b c d i : V) : Prop :=
  ¬G i a ∧ ¬G i b ∧ ¬G i c ∧ ¬G i d ∧ ¬core4 G a b c d i

variable {G : Graph V} {x p : Weights V}

omit [Fintype V] in
theorem cone1_eval (G : Graph V) (a i : V) :
    (cone1 (edge G a i) : ℝ) = 20 * bit (blank G a i) + 7 * bit (G a i) := by
  rw [← edge_plus (G := G) (i := a) (j := i),← edge_gap (G := G) (i := a) (j := i)]
  cases edge G a i <;> norm_num [cone1,bit]

omit [Fintype V] in
theorem cone4_eval (o : Oriented G) (a b c d i : V) :
    (cone4 (edge G a i) (edge G b i) (edge G c i) (edge G d i) : ℝ) =
    20 * bit (rest4 G a b c d i) + 7 * bit (core4 G a b c d i) := by
  unfold cone4
  split_ifs with em ep
  · simp only [edge_minus o] at em
    rcases em with e|e|e|e <;> simp [rest4,core4,e,o.asymm e]
  · simp only [edge_minus o,not_or] at em
    simp only [edge_plus] at ep
    norm_num [rest4,core4,ep,em.1,em.2.1,em.2.2.1,em.2.2.2]
  · simp only [edge_minus o,not_or] at em
    simp only [edge_plus] at ep
    norm_num [rest4,core4,ep,em.1,em.2.1,em.2.2.1,em.2.2.2]

def out4 (G : Graph V) (x : Weights V) (a b c d : V) : ℝ :=
  pair x fun i => (cone4 (edge G a i) (edge G b i) (edge G c i) (edge G d i) : ℝ)

theorem quad_cone (h : System G x p (7/20)) {a b c d : V} (e : G a d) (f : G b d)
    (g : G c d) : (20:ℝ) ≤ out4 G x a b c d := by
  unfold out4 pair
  simp_rw [cone4_eval h.orient]
  apply cone_integral
  apply h.forward.cone h.nn _ _ (fun j _ _ => h.load j)
  · rintro j ⟨aj,bj,cj,dj⟩ i ji
    by_cases l : core4 G a b c d i
    · exact Or.inl l
    exact Or.inr ⟨fun z => h.free ⟨a,j,i,aj,ji,z⟩,fun z => h.free ⟨b,j,i,bj,ji,z⟩,
      fun z => h.free ⟨c,j,i,cj,ji,z⟩,fun z => h.free ⟨d,j,i,dj,ji,z⟩,l⟩
  · refine ⟨d,h.load d,fun i di => ?_⟩
    by_cases l : core4 G a b c d i
    · exact Or.inl l
    exact Or.inr ⟨fun z => h.free ⟨a,d,i,e,di,z⟩,fun z => h.free ⟨b,d,i,f,di,z⟩,
      fun z => h.free ⟨c,d,i,g,di,z⟩,h.orient.asymm di,l⟩

theorem weighted_four (h : System G x p (7/20)) (l : Entry) (a b c d : Draw V) :
    0 ≤ (l.fourWt (frame G a b c d) : ℝ) * (out4 G x a.2 b.2 c.2 d.2 - 20) := by
  by_cases e : G a.2 d.2 ∧ G b.2 d.2 ∧ G c.2 d.2
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr (quad_cone h e.1 e.2.1 e.2.2))
  · simp [Entry.fourWt,frame,leaf,edge_plus,e]

theorem weighted_one (h : System G x p (7/20)) (l : Entry) (i : V) :
    0 ≤ (l.out : ℝ) * (20 * step (blank G) x i + 7 * step G x i - 20) :=
  mul_nonneg (by positivity) (by linarith only [h.forward_bound i])

theorem integral (o : Oriented G) (x p : Weights V) (l : Entry) (a b c d : Draw V) :
    pair (mass x p) (fun t => (l.ext (word G a b c d t) : ℝ)) =
    xPart G x l.l (stem G a b) (leaf G a b c) a.2 b.2 c.2 +
    pPart G p l.l a.2 +
    ((l.out : ℝ) * (20 * step (blank G) x a.2 + 7 * step G x a.2) +
      (l.fourWt (frame G a b c d) : ℝ) * out4 G x a.2 b.2 c.2 d.2) := by
  simp only [Entry.ext,Int.cast_add,expect_add]
  refine congrArg₂ (· + ·) (extra_integral o x p (fun _ _ => l.l) a b c) ?_
  rw [split_types]
  change pair x (fun i => ((↑l.out * cone1 (edge G a.2 i) +
      ↑(l.fourWt (frame G a b c d)) * cone4 (edge G a.2 i) (edge G b.2 i)
      (edge G c.2 i) (edge G d.2 i) : Int) : ℝ)) +
    (∑ i, p i * ((0 : Int) : ℝ)) = _
  simp only [Int.cast_zero,mul_zero,sum_const_zero,add_zero,Int.cast_add,Int.cast_mul,
    Int.cast_natCast,cone1_eval,expect_add,expect_const,expectBit]
  rfl

theorem entry_bound (h : System G x p (7/20)) (hp : total p ≤ 5/2)
    (l : Entry) (a b c d : Draw V) (ha : 0 < mass x p a) :
    0 ≤ (l.base (frame G a b c d) : ℝ) +
      pair (mass x p) (fun t => (l.ext (word G a b c d t) : ℝ)) := by
  rw [integral h.orient]
  have E : 0 ≤ (l.l.cap : ℝ) * (50 - 20 * total p) :=
    mul_nonneg (by positivity) (by linarith)
  have B : (l.l.balance : ℝ) * (step (back G) p a.2 - step (blank G) x a.2) = 0 := by
    simp [h.balance]
  unfold Entry.base Rule.base xPart pPart
  push_cast
  simp only [frame]
  linarith only [E,B,h.weighted_load l.l a b ha,h.weighted_two l.l a b,
    h.weighted_three l.l a b c,h.weighted_cut l.l a.2,weighted_one h l a.2,
    show 0 ≤ (l.fourWt ⟨stem G a b,leaf G a b c,leaf G a b d,edge G c.2 d.2⟩ : ℝ) *
      (out4 G x a.2 b.2 c.2 d.2 - 20) from weighted_four h l a b c d]

end Moments.Fifth
end

noncomputable section
namespace Moments.Fifth
open Arc

open Finset
variable {V : Type*} [Fintype V]

variable {G : Graph V} {x p : Weights V}

theorem permuted (h : System G x p (7/20)) (hp : total p ≤ 5/2)
    (l : Entry) (s : List Turn) (a b c d : Draw V) (ha : 0 < mass x p a)
    (hb : 0 < mass x p b) (hc : 0 < mass x p c) (hd : 0 < mass x p d) :
    0 ≤ (l.base (permR s (frame G a b c d)) : ℝ) +
      pair (mass x p) (fun t => (l.ext (permW s (word G a b c d t)) : ℝ)) := by
  induction s generalizing a b c d with
  | nil => exact entry_bound h hp l a b c d ha
  | cons u s ih =>
    simp only [permR,permW]
    cases u with
    | swap =>
      have hr : (frame G a b c d).x2 = frame G b a c d :=
        congrArg Word.r (word_x2 h.orient a b c d a)
      simp only [turnR,turnW,hr,word_x2 h.orient]
      exact ih b a c d hb ha hc hd
    | tri =>
      have hr : (frame G a b c d).x3 = frame G b c a d :=
        congrArg Word.r (word_x3 h.orient a b c d a)
      simp only [turnR,turnW,hr,word_x3 h.orient]
      exact ih b c a d hb hc ha hd
    | four =>
      have hr : (frame G a b c d).x4 = frame G b c d a :=
        congrArg Word.r (word_x4 h.orient a b c d a)
      simp only [turnR,turnW,hr,word_x4 h.orient]
      exact ih b c d a hb hc hd ha

theorem summed (h : System G x p (7/20)) (hp : total p ≤ 5/2)
    (L : List Entry) (a b c d : Draw V) (ha : 0 < mass x p a)
    (hb : 0 < mass x p b) (hc : 0 < mass x p c) (hd : 0 < mass x p d) :
    0 ≤ (rootSum (frame G a b c d) L : ℝ) +
      pair (mass x p) (fun t => (extraSum (word G a b c d t) L : ℝ)) := by
  induction L with
  | nil => simp [rootSum,extraSum,pair]
  | cons l L ih =>
    simp only [rootSum,extraSum,Int.cast_add,expect_add]
    rw [add_add_add_comm]
    exact add_nonneg (permuted h hp l l.order a b c d ha hb hc hd) ih

theorem nonnegative (h : System G x p (7/20)) (hp : total p ≤ 5/2)
    (D : Data) :
    0 ≤ avg4 G (mass x p) (rootScore D) + avg G (mass x p) (extraScore D) := by
  have hw := mass_nn h.nn h.nonneg
  unfold avg4 avg
  rw [← expect_add]
  apply expect_ge hw
  intro a ha
  rw [← expect_add]
  apply expect_ge hw
  intro b hb
  rw [← expect_add]
  apply expect_ge hw
  intro c hc
  rw [← expect_add]
  apply expect_ge hw
  intro d hd
  exact summed h hp (D (frame G a b c d)) a b c d ha hb hc hd

theorem expect_witness {w f : Weights V} (hw : 0 ≤ w) {i : V} (hi : 0 < w i)
    (h : ∀ j, f j ≤ 0) (e : f i < 0) : pair w f < 0 :=
  sum_neg' (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw j) (h j))
    ⟨i,mem_univ i,mul_neg_of_pos_of_neg hi e⟩

theorem root_negative (o : Oriented G) {w : Weights (Draw V)} (hw : 0 ≤ w)
    {i : V} (hi : 0 < w (false,i)) {D : Data} (h : Good D) :
    avg4 G w (rootScore D) < 0 := by
  have r (a b c d : Draw V) : eval4 G (rootScore D) a b c d ≤ 0 :=
    Int.cast_nonpos.mpr (h.root (frame G a b c d))
  apply expect_witness hw hi
  · exact fun a => expect_nonpos hw fun b => expect_nonpos hw fun c => expect_nonpos hw (r a b c)
  apply expect_witness hw hi
  · exact fun b => expect_nonpos hw fun c => expect_nonpos hw (r _ b c)
  apply expect_witness hw hi
  · exact fun c => expect_nonpos hw (r _ _ c)
  apply expect_witness hw hi (r _ _ _)
  have e : frame G (false,i) (false,i) (false,i) (false,i) = noneX := by
    simp [frame,stem,leaf,edge,o.loopless i,noneX]
  change (rootSum (frame G (false,i) (false,i) (false,i) (false,i))
    (D (frame G (false,i) (false,i) (false,i) (false,i))) : ℝ) < 0
  rw [e]
  exact_mod_cast h.some

theorem large [Nonempty V] (h : System G x p (7/20)) {D : Data} (ok : Good D) :
    5/2 < total p := by
  by_contra! hp
  have hw := mass_nn h.nn h.nonneg
  obtain ⟨i⟩ := ‹Nonempty V›
  have hi : 0 < mass x p (false,i) := h.positive i
  linarith only [nonnegative h hp D,root_negative h.orient hw hi ok,
    avg_nonpos h.orient (mass x p) h.free hw ok.fresh]

end Moments.Fifth
end

/- 8. Nonnegative and free integer multipliers -/

namespace Moments.Fifth
open Arc
def nothing3 : Arc → Arc → Arc → List Entry := fun _ _ _ => []
def emptyRows : Arc → Arc → Arc → Arc → Arc → Arc → List Entry := fun _ _ _ => nothing3

def line0 : List Entry := [
  ⟨[],⟨0,23,45,3,0,0⟩,0,0⟩,
  ⟨[.swap],⟨0,13078,0,9,0,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨0,35512132,0,83,0,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨0,90068124,0,81,0,0⟩,0,0⟩]

def line1 : List Entry := [
  ⟨[.four,.tri,.swap],⟨18226163,100000000,33376314,36,0,3455⟩,90,5974⟩,
  ⟨[.four,.tri,.four],⟨0,0,0,0,8835040,41798516⟩,0,0⟩,
  ⟨[.four,.four],⟨0,-92113965,0,0,0,535⟩,0,0⟩,
  ⟨[.swap],⟨85,49265860,0,65,63,0⟩,63,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,329,0⟩,0,0⟩,
  ⟨[],⟨14570349,26550367,0,47,0,0⟩,49,0⟩]

def line2 : List Entry := [
  ⟨[.four,.swap],⟨153,16074241,55753320,83,287,0⟩,11611,947268⟩,
  ⟨[.four,.four,.swap],⟨117,70253527,0,49,3586442,50142281⟩,33700864,0⟩,
  ⟨[.tri],⟨16059972,19800706,0,35,0,1688751⟩,224,0⟩,
  ⟨[.four,.swap,.four],⟨0,0,0,0,0,2028⟩,0,0⟩,
  ⟨[.swap],⟨0,0,0,0,856,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,497953,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,3489348,0⟩,0,0⟩,
  ⟨[],⟨29254897,54464443,0,64,0,0⟩,125,0⟩]

def line3 : List Entry := [
  ⟨[.four,.swap],⟨592,6154794,76715820,18125460,2085619,0⟩,1774,26507⟩,
  ⟨[.tri],⟨14529235,38569529,0,4389387,0,51952361⟩,1071427,0⟩,
  ⟨[.four,.tri,.four],⟨6922686,-22815931,0,2136511,0,26436⟩,5746,0⟩,
  ⟨[.four,.four],⟨0,0,0,0,0,28030⟩,0,0⟩,
  ⟨[.swap],⟨0,0,0,0,14855478,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,45618508,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,27875,0⟩,0,0⟩,
  ⟨[],⟨38612683,52311885,0,2276,0,0⟩,1157,0⟩]

def line4 : List Entry := [
  ⟨[.four,.tri],⟨9,35654338,15953238,103,68,0⟩,26,760⟩,
  ⟨[.four,.tri,.four],⟨80,100000000,0,1120,0,747⟩,63,0⟩,
  ⟨[.four,.four],⟨0,0,0,0,0,1136⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,19664270,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,33145,0⟩,0,0⟩,
  ⟨[],⟨20181921,24857381,0,76,0,0⟩,54,0⟩,
  ⟨[.swap],⟨0,-93247416,0,0,0,0⟩,0,0⟩]

def line5 : List Entry := [
  ⟨[.tri,.swap],⟨32,35484553,55848384,4,9,24818149⟩,8,0⟩,
  ⟨[.four,.tri,.swap],⟨19988310,99993819,0,3,46,86008626⟩,7,0⟩,
  ⟨[.swap],⟨52,40770455,0,4,18,0⟩,6,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,8805092,0⟩,0,0⟩,
  ⟨[.four,.tri,.tri],⟨0,0,0,0,60,0⟩,0,0⟩,
  ⟨[],⟨527,25394335,0,4,0,0⟩,9,0⟩]

def line6 : List Entry := [
  ⟨[.tri,.swap],⟨181,11664142,70298924,1071,764,48308865⟩,300,0⟩,
  ⟨[.four,.tri,.swap],⟨24034531,8914181,0,1811,0,36878660⟩,801,0⟩,
  ⟨[.swap],⟨20971972,60303083,0,353,10296999,0⟩,1475,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,24274793,0⟩,0,0⟩,
  ⟨[.four,.tri,.tri],⟨0,0,0,0,724451,0⟩,0,0⟩,
  ⟨[],⟨10250197,63921414,0,476,0,0⟩,1322,0⟩]

def line7 : List Entry := [
  ⟨[.tri,.swap],⟨6,63855475,20371709,1133565,296,13666958⟩,78,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,37,8897643⟩,0,0⟩,
  ⟨[.swap],⟨44,25095754,0,14,59,0⟩,50,0⟩,
  ⟨[.four,.tri,.tri],⟨16198825,17376314,0,11,44,0⟩,20,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,41,0⟩,0,0⟩,
  ⟨[],⟨11428312,7335234,0,11,0,0⟩,27,0⟩]

def line8 : List Entry := [
  ⟨[.tri,.swap],⟨208,-11416330,51319467,4,41,48335282⟩,7,0⟩,
  ⟨[.swap],⟨291,14330888,0,4,18,0⟩,12,0⟩,
  ⟨[.four,.tri,.swap],⟨1267,52723385,0,4,46318991,0⟩,7,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,78,0⟩,0,0⟩,
  ⟨[],⟨33642452,35420786,0,4,0,0⟩,7,0⟩]

def line9 : List Entry := [
  ⟨[.tri,.swap],⟨1150,9246522,27347093,13,304,1353⟩,139,0⟩,
  ⟨[.swap],⟨22682825,-211068,0,16,30,0⟩,27,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,41504307,0⟩,0,0⟩,
  ⟨[],⟨222,50715485,0,14,0,0⟩,28,0⟩,
  ⟨[.four,.tri,.swap],⟨4177281,-16424113,0,11,0,0⟩,38,0⟩]

def line10 : List Entry := [
  ⟨[.tri,.swap],⟨16,29183479,24127759,20978379,692,2702517⟩,227,0⟩,
  ⟨[.swap],⟨4703885,-7677462,0,68,4239485,0⟩,439,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,2331,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,1427,0⟩,0,0⟩,
  ⟨[],⟨23616997,24272763,0,70,0,0⟩,9270567,0⟩,
  ⟨[.four,.tri,.swap],⟨10360,3938295,0,53,0,0⟩,2134414,0⟩]

def line11 : List Entry := [
  ⟨[.tri,.swap],⟨164,75533681,59731284,267,1448,58819540⟩,6255758,0⟩,
  ⟨[.swap],⟨5901873,8746426,0,5301753,3041,0⟩,1011,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,778,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,1600,0⟩,0,0⟩,
  ⟨[],⟨19638903,44646696,0,638,0,0⟩,150,0⟩,
  ⟨[.four,.tri,.swap],⟨55256893,6346229,0,309,0,0⟩,295,0⟩]

def line12 : List Entry := [
  ⟨[.four,.swap],⟨2,40382988,856190,3237273,11,500⟩,6,0⟩,
  ⟨[.four,.swap,.tri],⟨3,-5155689,0,408,34735,0⟩,12,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,36,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨662,100000000,0,9,0,0⟩,18,0⟩,
  ⟨[],⟨0,-99964654,0,0,0,0⟩,0,0⟩]

def line13 : List Entry := [
  ⟨[.tri,.swap],⟨19981536,45038565,76283124,5,11,42594735⟩,9,0⟩,
  ⟨[.swap],⟨34402466,23663140,0,4,150,0⟩,10,0⟩,
  ⟨[.tri,.four,.tri],⟨19091211,60626434,0,4,79,0⟩,6,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,38894687,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨35742893,-4672129,0,4,0,0⟩,8,0⟩]

def line14 : List Entry := [
  ⟨[.four,.tri,.swap],⟨519,100000000,10462756,5590674,0,0⟩,2096,957⟩,
  ⟨[.four,.four],⟨0,5567111,0,0,0,2106⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,22515712,0⟩,0,0⟩,
  ⟨[],⟨1375,-3164230,0,230,0,0⟩,208,0⟩,
  ⟨[.swap],⟨0,-100000000,0,0,0,0⟩,0,0⟩]

def line15 : List Entry := [
  ⟨[.tri,.swap],⟨2638272,100000000,27441024,14,0,20939055⟩,51,0⟩,
  ⟨[.four,.tri,.swap],⟨281,42286465,0,21,45023199,0⟩,23,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,1486,0⟩,0,0⟩,
  ⟨[],⟨140,20028092,0,26,0,0⟩,23,0⟩,
  ⟨[.swap],⟨0,-53396512,0,0,0,0⟩,0,0⟩]

def line16 : List Entry := [
  ⟨[.tri],⟨5535556,56195769,55241789,9714360,0,14250650⟩,3009,0⟩,
  ⟨[.tri,.tri],⟨13289,-19770793,0,2084,9186,0⟩,9696,0⟩,
  ⟨[.four,.tri,.tri],⟨3852,22241670,0,14495,19500478,0⟩,24229,0⟩,
  ⟨[.swap],⟨0,0,0,0,27628472,0⟩,0,0⟩,
  ⟨[],⟨64799571,35587699,0,1690,0,0⟩,1738,0⟩]

def line17 : List Entry := [
  ⟨[.tri],⟨924,73786295,59183521,1420,0,3157⟩,1120,0⟩,
  ⟨[.tri,.tri],⟨272,52606799,0,650,5742663,0⟩,770,0⟩,
  ⟨[.four,.tri,.tri],⟨4984896,39577764,0,1094,17057002,0⟩,12377,0⟩,
  ⟨[.swap],⟨0,0,0,0,1391,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,22629645,0⟩,0,0⟩,
  ⟨[],⟨97518488,16871790,0,389,0,0⟩,4313,0⟩]

def line18 : List Entry := [
  ⟨[.tri,.swap],⟨22284139,100000000,11268636,713,0,1993⟩,477,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,2274,0⟩,0,0⟩,
  ⟨[],⟨5878984,-471641,0,262,0,0⟩,1775,0⟩,
  ⟨[.four,.tri,.swap],⟨604,19230322,0,467,0,0⟩,607,0⟩,
  ⟨[.swap],⟨0,-89659657,0,0,0,0⟩,0,0⟩]

def line19 : List Entry := [
  ⟨[.tri],⟨4388658,22945452,62233233,5166,0,3494268⟩,1267,0⟩,
  ⟨[.tri,.tri],⟨933,15175011,0,26328,16264246,0⟩,998,0⟩,
  ⟨[.swap],⟨0,0,0,0,5143,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,14952627,0⟩,0,0⟩,
  ⟨[],⟨71261174,16434380,0,1320,0,0⟩,8574644,0⟩,
  ⟨[.four,.tri,.swap],⟨31118955,41217646,0,1603,0,0⟩,5499666,0⟩]

def line20 : List Entry := [
  ⟨[.four,.swap],⟨3807824,100000000,16680371,372,0,4205688⟩,227,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,7339507,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨26347317,100000000,0,71,0,0⟩,134,0⟩,
  ⟨[],⟨0,-83708707,0,0,0,0⟩,0,0⟩,
  ⟨[.swap],⟨0,-74304095,0,0,0,0⟩,0,0⟩]

def line21 : List Entry := [
  ⟨[.tri,.swap],⟨25665431,100000000,36084444,15,0,22779988⟩,81,0⟩,
  ⟨[.tri,.four,.tri],⟨167,23343980,0,24,15647780,0⟩,28,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,25016070,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨104,24867419,0,18,0,0⟩,1101435,0⟩,
  ⟨[.swap],⟨0,-97371150,0,0,0,0⟩,0,0⟩]

def line22 : List Entry := [
  ⟨[.swap],⟨12840814,27027208,27508416,10,88,0⟩,68,0⟩,
  ⟨[.tri,.swap],⟨11457410,11893875,0,14,21442028,0⟩,17,0⟩,
  ⟨[.four,.tri,.swap],⟨12257741,18615465,0,11,10772138,0⟩,73,0⟩,
  ⟨[],⟨575,-8942177,0,16,0,0⟩,61,0⟩]

def line23 : List Entry := [
  ⟨[.swap],⟨367,29615244,20748676,54,34220676,0⟩,150,0⟩,
  ⟨[.tri,.swap],⟨15891136,1644966,0,22,324,0⟩,110,0⟩,
  ⟨[],⟨1758041,17690173,0,20,0,0⟩,51,0⟩,
  ⟨[.four,.tri,.swap],⟨722,-6576293,0,21,0,0⟩,54,0⟩]

def line24 : List Entry := [
  ⟨[.swap],⟨31428677,36979105,52300356,44,630,0⟩,195,0⟩,
  ⟨[.tri,.swap],⟨364,41831485,0,101,26738191,0⟩,164,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,337,0⟩,0,0⟩,
  ⟨[],⟨13628745,13225080,0,87,0,0⟩,1736245,0⟩,
  ⟨[.four,.tri,.swap],⟨57217134,28130560,0,74,0,0⟩,50,0⟩]

def line25 : List Entry := [
  ⟨[.tri,.swap],⟨27,28212448,32777088,18,16546342,0⟩,29,0⟩,
  ⟨[.four,.swap,.tri],⟨65,6542813,0,18,17962676,0⟩,17,0⟩,
  ⟨[.four,.tri,.swap],⟨47433506,100000000,0,12,0,0⟩,35,0⟩,
  ⟨[],⟨0,-81724095,0,0,0,0⟩,0,0⟩]

def line26 : List Entry := [
  ⟨[.four,.tri,.swap],⟨104,100000000,87,2,110,0⟩,4,0⟩,
  ⟨[],⟨0,-100000000,0,0,0,0⟩,0,0⟩,
  ⟨[.swap],⟨0,-87059785,0,0,0,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨0,100000000,0,0,0,0⟩,0,0⟩]

def line27 : List Entry := [
  ⟨[.four,.tri,.swap],⟨678,92765442,368,15,33,0⟩,32,0⟩,
  ⟨[.tri,.swap],⟨141,96464438,0,10,0,0⟩,25,0⟩,
  ⟨[],⟨0,-100000000,0,0,0,0⟩,0,0⟩,
  ⟨[.swap],⟨0,-100000000,0,0,0,0⟩,0,0⟩]

def line28 : List Entry := [
  ⟨[.swap],⟨71,1587407,2511536,25,197,0⟩,121,0⟩,
  ⟨[],⟨92,2978726,0,20,0,0⟩,219,0⟩,
  ⟨[.four,.tri,.swap],⟨6277522,99393904,0,38,0,0⟩,582,0⟩,
  ⟨[.tri,.swap],⟨0,-100000000,0,0,0,0⟩,0,0⟩]

def line29 : List Entry := [
  ⟨[.four,.swap,.tri],⟨172,-6845598,10985932,124,3328950,0⟩,302,0⟩,
  ⟨[.tri,.swap],⟨85,-2664104,0,355,0,0⟩,105,0⟩,
  ⟨[.four,.tri,.swap],⟨24134663,100000000,0,144,0,0⟩,193,0⟩,
  ⟨[],⟨0,-84954351,0,0,0,0⟩,0,0⟩]

def line30 : List Entry := [
  ⟨[.four,.swap,.tri],⟨7,3766434,3639467,10641272,54,0⟩,66,0⟩,
  ⟨[.four,.tri,.swap],⟨2181641,100000000,0,31,0,0⟩,69,0⟩,
  ⟨[],⟨0,-100000000,0,0,0,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨0,218,0,0,0,0⟩,0,0⟩]

def line31 : List Entry := [
  ⟨[.four,.tri,.swap],⟨3146260,100000000,1258560,41,0,0⟩,141,0⟩,
  ⟨[],⟨0,-100000000,0,0,0,0⟩,0,0⟩,
  ⟨[.swap],⟨0,-99999823,0,0,0,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨0,100000000,0,0,0,0⟩,0,0⟩]

def line32 : List Entry := [
  ⟨[.four,.tri,.swap],⟨-40358107,38878060,24814035,9,15,90⟩,10,81005614⟩,
  ⟨[.tri,.swap],⟨416,10919068,0,6,94,41262⟩,17,0⟩,
  ⟨[.four,.tri,.four],⟨0,0,0,0,87,21343951⟩,0,0⟩,
  ⟨[.swap],⟨76,-9152077,0,7,15,0⟩,13,0⟩,
  ⟨[.four,.four],⟨0,0,0,0,0,238⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,1087,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,80,0⟩,0,0⟩,
  ⟨[],⟨102,26280964,0,6,0,0⟩,11,0⟩]

def line33 : List Entry := [
  ⟨[.four,.tri],⟨87,1071939,23254532,20,0,207⟩,57,23335140⟩,
  ⟨[.four,.tri,.four],⟨-11130903,21029030,0,21,130,354⟩,46,0⟩,
  ⟨[.tri,.swap],⟨0,0,0,0,206,37781819⟩,0,0⟩,
  ⟨[.swap],⟨7205521,12672023,0,20,84,0⟩,56,0⟩,
  ⟨[.four,.four],⟨0,0,0,0,0,285⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,1142,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,96,0⟩,0,0⟩,
  ⟨[],⟨941915,25806251,0,28,0,0⟩,42,0⟩]

def line34 : List Entry := [
  ⟨[.four,.tri],⟨8,36534963,14447769,6,11,21⟩,9,44157047⟩,
  ⟨[.four,.tri,.four],⟨-30476688,42267690,0,9,16,58⟩,8,0⟩,
  ⟨[.tri,.swap],⟨0,0,0,0,18,844⟩,0,0⟩,
  ⟨[.swap],⟨19755101,-5852848,0,5,2682127,0⟩,22,0⟩,
  ⟨[.four,.four],⟨0,0,0,0,0,162⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,277,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,31,0⟩,0,0⟩,
  ⟨[],⟨327,2266728,0,5,0,0⟩,11,0⟩]

def line35 : List Entry := [
  ⟨[.four,.swap],⟨9603330,14222187,16506263,20,169,0⟩,169,27037847⟩,
  ⟨[.four,.four,.swap],⟨-52763540,48381829,0,37,65,878⟩,50,0⟩,
  ⟨[.tri],⟨181,-22849449,0,27,0,29636365⟩,63,0⟩,
  ⟨[.four,.swap,.four],⟨0,0,0,0,0,2025023⟩,0,0⟩,
  ⟨[.swap],⟨0,0,0,0,297,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,35279,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,66,0⟩,0,0⟩,
  ⟨[],⟨25689315,23178866,0,34,0,0⟩,41,0⟩]

def line36 : List Entry := [
  ⟨[.four,.swap],⟨217,-3522032,24054979,190,137,0⟩,170,11109050⟩,
  ⟨[.tri],⟨9480062,11251746,0,125,0,10554170⟩,112,0⟩,
  ⟨[.four,.tri,.four],⟨-5552935,13055152,0,256,0,2199⟩,728,0⟩,
  ⟨[.four,.four],⟨0,0,0,0,0,5297839⟩,0,0⟩,
  ⟨[.swap],⟨0,0,0,0,787,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,335,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,6912052,0⟩,0,0⟩,
  ⟨[],⟨22331987,9415494,0,131,0,0⟩,149,0⟩]

def line37 : List Entry := [
  ⟨[.four,.swap],⟨73,24796036,16243246,73,84,0⟩,61,3047563⟩,
  ⟨[.four,.four],⟨0,0,0,0,92,57⟩,0,0⟩,
  ⟨[.tri],⟨9398437,-406981,0,27,0,4138980⟩,53,0⟩,
  ⟨[.four,.tri,.four],⟨996884,10937225,0,35,0,6272939⟩,99,0⟩,
  ⟨[.swap],⟨0,0,0,0,241,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,68,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,73,0⟩,0,0⟩,
  ⟨[],⟨16752262,19776970,0,22,0,0⟩,70,0⟩]

def line38 : List Entry := [
  ⟨[.four,.swap],⟨29,-13868541,17791099,50,44,0⟩,39,4689266⟩,
  ⟨[.four,.swap,.four],⟨41,45594988,0,24,71,2754623⟩,70,0⟩,
  ⟨[.four,.four,.swap],⟨10744429,8020042,0,26,0,93⟩,26,0⟩,
  ⟨[.tri],⟨0,0,0,0,0,12498172⟩,0,0⟩,
  ⟨[.swap],⟨0,0,0,0,7984,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,81,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,49,0⟩,0,0⟩,
  ⟨[],⟨13782600,17798631,0,16,0,0⟩,67,0⟩]

def line39 : List Entry := [
  ⟨[.four,.swap],⟨2,13922021,6436482,7,9,86⟩,4,9203224⟩,
  ⟨[.four,.swap,.four],⟨3,18871828,0,7,11,14⟩,5,0⟩,
  ⟨[.four,.four],⟨0,0,0,0,22,64⟩,0,0⟩,
  ⟨[.tri],⟨0,0,0,0,0,1139⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨-10121305,15347687,0,10,8,0⟩,6,0⟩,
  ⟨[.swap],⟨0,0,0,0,14,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,33,0⟩,0,0⟩,
  ⟨[],⟨17007845,-1737550,0,3,0,0⟩,8,0⟩]

def line40 : List Entry := [
  ⟨[.tri,.swap],⟨107,24211831,20030969,6,13,73163423⟩,11,0⟩,
  ⟨[.four,.tri,.swap],⟨-66608762,57459369,0,8,45,30699846⟩,7,0⟩,
  ⟨[.swap],⟨196,-27391124,0,4,46,0⟩,10,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,12822334,0⟩,0,0⟩,
  ⟨[.four,.tri,.tri],⟨0,0,0,0,52,0⟩,0,0⟩,
  ⟨[],⟨78,17093086,0,5,0,0⟩,7,0⟩]

def line41 : List Entry := [
  ⟨[.tri,.swap],⟨34,14750562,22332094,138,170,43715946⟩,155,0⟩,
  ⟨[.four,.tri,.swap],⟨-10421550,21613474,0,50,0,187⟩,48,0⟩,
  ⟨[.swap],⟨19097636,-21845981,0,38,39061,0⟩,90,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,3397227,0⟩,0,0⟩,
  ⟨[.four,.tri,.tri],⟨0,0,0,0,60,0⟩,0,0⟩,
  ⟨[],⟨953,36739089,0,46,0,0⟩,67,0⟩]

def line42 : List Entry := [
  ⟨[.tri,.swap],⟨5,29468336,1089313,204,141,25722329⟩,51,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,89,322⟩,0,0⟩,
  ⟨[.swap],⟨323388,3379467,0,25,59,0⟩,30,0⟩,
  ⟨[.four,.tri,.tri],⟨-29216609,16243774,0,74,72,0⟩,33,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,104,0⟩,0,0⟩,
  ⟨[],⟨5893033,-5479902,0,14,0,0⟩,38,0⟩]

def line43 : List Entry := [
  ⟨[.tri,.swap],⟨91,8748706,9841286,4,54,48557340⟩,9,0⟩,
  ⟨[.swap],⟨46,-8906536,0,5,14,0⟩,11,0⟩,
  ⟨[.four,.tri,.swap],⟨-51078688,43601320,0,7,247,0⟩,7,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,58,0⟩,0,0⟩,
  ⟨[],⟨27124010,27837680,0,4,0,0⟩,7,0⟩]

def line44 : List Entry := [
  ⟨[.tri,.swap],⟨19,-27721139,6116945,14,102,9840819⟩,38,0⟩,
  ⟨[.swap],⟨568884,3687419,0,10,37,0⟩,27,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,129,0⟩,0,0⟩,
  ⟨[],⟨8266788,19601840,0,17,0,0⟩,19,0⟩,
  ⟨[.four,.tri,.swap],⟨-3384548,3212333,0,13,0,0⟩,19,0⟩]

def line45 : List Entry := [
  ⟨[.tri,.swap],⟨27,20396095,9980515,15477839,11779945,6624319⟩,735,0⟩,
  ⟨[.swap],⟨636333,-1389812,0,47,1955450,0⟩,689,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,247,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,478477,0⟩,0,0⟩,
  ⟨[],⟨12150039,6541777,0,64,0,0⟩,376,0⟩,
  ⟨[.four,.tri,.swap],⟨-18736325,9108117,0,274,0,0⟩,160,0⟩]

def line46 : List Entry := [
  ⟨[.tri,.swap],⟨22,-14304462,10692055,79,213,11291970⟩,132,0⟩,
  ⟨[.swap],⟨35,-4629934,0,2240428,452,0⟩,136,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,1075923,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,164,0⟩,0,0⟩,
  ⟨[],⟨14257473,18371244,0,554,0,0⟩,449,0⟩,
  ⟨[.four,.tri,.swap],⟨-1353906,4739900,0,570,0,0⟩,90,0⟩]

def line47 : List Entry := [
  ⟨[.tri,.swap],⟨2,425898,1785345,10932098,13,57⟩,7,0⟩,
  ⟨[.four],⟨3,-7532174,0,1461788,0,37⟩,13,0⟩,
  ⟨[.swap],⟨0,0,0,0,32,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,24,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,21,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,33,0⟩,0,0⟩,
  ⟨[],⟨7284190,-4883577,0,17,0,0⟩,15,0⟩,
  ⟨[.four,.tri,.swap],⟨-10877151,4027677,0,32,0,0⟩,14,0⟩]

def line48 : List Entry := [
  ⟨[.tri,.swap],⟨34,-12352349,10857409,5,13,19257143⟩,10,0⟩,
  ⟨[.swap],⟨2867785,-3773351,0,4,37,0⟩,9,0⟩,
  ⟨[.tri,.four,.tri],⟨58,9681520,0,4,11941,0⟩,9,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,12398934,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-7392467,5049375,0,7,0,0⟩,6,0⟩]

def line49 : List Entry := [
  ⟨[.tri,.swap],⟨5,10535285,8910988,4247608,82,18261080⟩,41,0⟩,
  ⟨[.tri,.four],⟨0,0,0,0,2610,2608502⟩,0,0⟩,
  ⟨[.swap],⟨445793,-3925067,0,18,195,0⟩,37,0⟩,
  ⟨[.tri,.four,.tri],⟨36,7875817,0,29,193,0⟩,231,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,78,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-1802440,10179609,0,42,0,0⟩,38,0⟩]

def line50 : List Entry := [
  ⟨[.tri,.swap],⟨9,-7853595,12889223,5,21,20811578⟩,7,0⟩,
  ⟨[.tri,.swap,.four],⟨8,8690734,0,6,16,5150568⟩,9,0⟩,
  ⟨[.tri,.four,.tri],⟨39,7963148,0,5,13,0⟩,7,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,224,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,186,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨6260354,8407757,0,9,0,0⟩,7,0⟩]

def line51 : List Entry := [
  ⟨[.tri,.swap],⟨1,-8189314,3642162,6723854,6,22⟩,3,7283915⟩,
  ⟨[.tri,.swap,.four],⟨1,-858180,0,54,15,23⟩,4,0⟩,
  ⟨[.tri,.four],⟨0,0,0,0,26,288⟩,0,0⟩,
  ⟨[.four],⟨0,0,0,0,0,16⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨2,4796573,0,15,9,0⟩,8,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,13,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,9,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-2549526,7284296,0,30,0,0⟩,4,0⟩]

def line52 : List Entry := [
  ⟨[.four,.tri,.swap],⟨-32623077,16346446,22219267,2345308,256,0⟩,239,23320192⟩,
  ⟨[.tri,.swap],⟨21739692,81490029,0,181,0,1013⟩,255,0⟩,
  ⟨[.four,.four],⟨0,0,0,0,0,8745595⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,15186297,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,17652930,0⟩,0,0⟩,
  ⟨[],⟨160,43930691,0,64,0,0⟩,51,0⟩,
  ⟨[.swap],⟨0,-100000000,0,0,0,0⟩,0,0⟩]

def line53 : List Entry := [
  ⟨[.four,.tri,.tri],⟨-65383464,32199505,19725845,1640771,2715168,0⟩,3983897,16148672⟩,
  ⟨[.tri],⟨32656416,-5202813,0,157516,0,18341444⟩,4830,0⟩,
  ⟨[.four,.four],⟨1798,-29573669,0,2126788,0,5317583⟩,4924,0⟩,
  ⟨[.four,.swap,.four],⟨0,0,0,0,0,16305669⟩,0,0⟩,
  ⟨[.swap],⟨0,0,0,0,6150265,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,1792,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,3570705,0⟩,0,0⟩,
  ⟨[],⟨6937609,19574092,0,9874,0,0⟩,2369,0⟩]

def line54 : List Entry := [
  ⟨[.four,.tri],⟨377,1727845,14579959,106,793,0⟩,2257,12287383⟩,
  ⟨[.four,.tri,.four],⟨-16727045,13188075,0,278,334,10867644⟩,235,0⟩,
  ⟨[.tri],⟨535,-21899507,0,115,0,6453626⟩,1016,0⟩,
  ⟨[.four,.four],⟨0,0,0,0,0,17801405⟩,0,0⟩,
  ⟨[.swap],⟨0,0,0,0,5330933,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,1461,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,422432,0⟩,0,0⟩,
  ⟨[],⟨5864,29594804,0,237,0,0⟩,209,0⟩]

def line55 : List Entry := [
  ⟨[.four,.swap],⟨2129,90450928,6875522,99,0,0⟩,2139,13350⟩,
  ⟨[.four,.four,.swap],⟨-23675540,16140846,0,209,0,11148241⟩,3307442,0⟩,
  ⟨[.tri],⟨0,-100000000,0,0,0,38007⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,8586457,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,385,0⟩,0,0⟩,
  ⟨[],⟨17763879,-20691158,0,397,0,0⟩,1966,0⟩]

def line56 : List Entry := [
  ⟨[.four,.tri],⟨7759,18426898,8445990,175,206,0⟩,161,5387347⟩,
  ⟨[.tri],⟨564542,-17515907,0,105,0,15537490⟩,146,0⟩,
  ⟨[.four,.tri,.four],⟨-8371459,-9495112,0,153,0,7241109⟩,94,0⟩,
  ⟨[.four,.four],⟨0,0,0,0,0,8838⟩,0,0⟩,
  ⟨[.swap],⟨0,0,0,0,1468,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,8883,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,1001,0⟩,0,0⟩,
  ⟨[],⟨726983,1681434,0,94,0,0⟩,118,0⟩]

def line57 : List Entry := [
  ⟨[.four,.swap],⟨2044041,100000000,3254815,37,0,615⟩,88,67907⟩,
  ⟨[.four,.four],⟨0,0,0,0,547,8605691⟩,0,0⟩,
  ⟨[.tri],⟨0,-97490586,0,0,0,7753⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨-10437718,-12572440,0,70,104,0⟩,88,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,7758,0⟩,0,0⟩,
  ⟨[],⟨7839920,504272,0,64,0,0⟩,168,0⟩]

def line58 : List Entry := [
  ⟨[.tri,.swap],⟨38146939,94756193,21941007,18,0,17806509⟩,81,0⟩,
  ⟨[.four,.tri,.swap],⟨-57171731,38494345,0,70,28615216,0⟩,26,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,7547898,0⟩,0,0⟩,
  ⟨[],⟨19907462,22695083,0,31,0,0⟩,55,0⟩,
  ⟨[.swap],⟨0,-100000000,0,0,0,0⟩,0,0⟩]

def line59 : List Entry := [
  ⟨[.tri],⟨34719827,7915276,30973204,1098446,0,9189179⟩,1177294,0⟩,
  ⟨[.tri,.tri],⟨250629,-13762803,0,4046836,252110,0⟩,589351,0⟩,
  ⟨[.four,.tri,.tri],⟨-42397142,34265479,0,2371032,15453460,0⟩,2502404,0⟩,
  ⟨[.swap],⟨0,0,0,0,10241666,0⟩,0,0⟩,
  ⟨[],⟨40251509,33155661,0,398195,0,0⟩,346483,0⟩]

def line60 : List Entry := [
  ⟨[.tri],⟨38935237,23399216,19855253,1034,0,14296⟩,2261041,0⟩,
  ⟨[.tri,.tri],⟨141,-4050657,0,4226318,1867,0⟩,301,0⟩,
  ⟨[.four,.tri,.tri],⟨-53649474,16278366,0,486,1075,0⟩,1903,0⟩,
  ⟨[.swap],⟨0,0,0,0,1172,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,4147,0⟩,0,0⟩,
  ⟨[],⟨59317224,-2466287,0,399,0,0⟩,1321,0⟩]

def line61 : List Entry := [
  ⟨[.tri,.swap],⟨9992135,86995307,4144008,110,0,151730⟩,853,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,654,0⟩,0,0⟩,
  ⟨[],⟨8847412,153503,0,182,0,0⟩,120,0⟩,
  ⟨[.four,.tri,.swap],⟨-8633467,10009672,0,103,0,0⟩,386,0⟩,
  ⟨[.swap],⟨0,-100000000,0,0,0,0⟩,0,0⟩]

def line62 : List Entry := [
  ⟨[.tri],⟨19060783,-5006682,14806303,164,0,979⟩,2618249,0⟩,
  ⟨[.tri,.tri],⟨2550736,17433294,0,811409,2021,0⟩,1892,0⟩,
  ⟨[.swap],⟨0,0,0,0,1601,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,2156669,0⟩,0,0⟩,
  ⟨[],⟨31964684,-2853561,0,147,0,0⟩,46599,0⟩,
  ⟨[.four,.tri,.swap],⟨-24321947,9055243,0,868,0,0⟩,2405517,0⟩]

def line63 : List Entry := [
  ⟨[.tri,.swap],⟨22132,100000000,3044192,842,0,369⟩,312,0⟩,
  ⟨[.four],⟨0,-86989461,0,0,0,3805266⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,369,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,8043376,0⟩,0,0⟩,
  ⟨[],⟨17465682,-4001903,0,177,0,0⟩,220,0⟩,
  ⟨[.four,.tri,.swap],⟨-21728246,-4312576,0,164,0,0⟩,371,0⟩]

def line64 : List Entry := [
  ⟨[.tri,.swap],⟨14958623,90013174,2826875,19,0,5605776⟩,50,0⟩,
  ⟨[.tri,.four,.tri],⟨51,15151090,0,23,78,0⟩,37,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,5860085,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-19357692,7779417,0,42,0,0⟩,138,0⟩,
  ⟨[.swap],⟨0,-100000000,0,0,0,0⟩,0,0⟩]

def line65 : List Entry := [
  ⟨[.tri,.four],⟨207,29564570,20284817,1336,12639216,7164135⟩,660,0⟩,
  ⟨[.tri],⟨19929287,-13453904,0,1357,0,9277⟩,1102096,0⟩,
  ⟨[.tri,.four,.tri],⟨1333418,24199558,0,1276,43540,0⟩,2321431,0⟩,
  ⟨[.swap],⟨0,0,0,0,9204,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,16690,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-2975279,5558639,0,5090878,0,0⟩,5807893,0⟩]

def line66 : List Entry := [
  ⟨[.tri,.swap],⟨12593102,100000000,11165181,152,0,369⟩,266,5332680⟩,
  ⟨[.tri,.four],⟨0,0,0,0,369,2024178⟩,0,0⟩,
  ⟨[.four],⟨0,-89078669,0,0,0,4910946⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨139,9053903,0,141132,59,0⟩,54,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,1757456,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨1201305,-7160152,0,284,0,0⟩,38,0⟩]

def line67 : List Entry := [
  ⟨[.four,.tri,.swap],⟨-67952716,24524916,28686877,56,86,55724631⟩,31,0⟩,
  ⟨[.four,.tri,.four],⟨0,0,0,0,51,13627224⟩,0,0⟩,
  ⟨[.swap],⟨427,23440691,0,30,527,0⟩,89,0⟩,
  ⟨[.tri,.swap],⟨1583,22902351,0,20,658,0⟩,117,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,8444465,0⟩,0,0⟩,
  ⟨[],⟨61869652,-12139098,0,23,0,0⟩,301,0⟩]

def line68 : List Entry := [
  ⟨[.four,.tri,.four],⟨-54305438,17582895,21830593,174,202,5330755⟩,117,0⟩,
  ⟨[.four,.tri],⟨333,10404141,0,3261593,0,6592574⟩,80,0⟩,
  ⟨[.swap],⟨68248126,-17048764,0,43,408530,0⟩,384,0⟩,
  ⟨[.tri,.swap],⟨0,0,0,0,236,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,289,0⟩,0,0⟩,
  ⟨[],⟨26179993,7944391,0,145,0,0⟩,84,0⟩]

def line69 : List Entry := [
  ⟨[.four,.tri],⟨55,18805094,16134295,5,54,30909845⟩,9,0⟩,
  ⟨[.four,.tri,.four],⟨-37600960,12549825,0,8,9,3869⟩,8,0⟩,
  ⟨[.swap],⟨47022177,4127882,0,4,84,0⟩,9,0⟩,
  ⟨[.tri,.swap],⟨0,0,0,0,411,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,59,0⟩,0,0⟩,
  ⟨[],⟨90,-5040939,0,5,0,0⟩,8,0⟩]

def line70 : List Entry := [
  ⟨[.four,.swap,.four],⟨11923906,13407440,4963675,58,0,609⟩,78,0⟩,
  ⟨[.tri,.swap],⟨2415,27147836,0,46,26434282,0⟩,186,0⟩,
  ⟨[.four,.tri,.swap],⟨-90347077,61245804,0,140,11985342,0⟩,51,0⟩,
  ⟨[.swap],⟨0,0,0,0,148,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,118,0⟩,0,0⟩,
  ⟨[],⟨52408742,-21331920,0,27,0,0⟩,239,0⟩]

def line71 : List Entry := [
  ⟨[.four,.swap,.four],⟨16449568,26646379,5554783,298,0,4127004⟩,135,0⟩,
  ⟨[.tri,.swap],⟨210,-2726175,0,127,6035327,0⟩,4438151,0⟩,
  ⟨[.four,.four,.tri],⟨-33338256,14745758,0,284,249,0⟩,2748,0⟩,
  ⟨[.swap],⟨0,0,0,0,730,0⟩,0,0⟩,
  ⟨[],⟨16170324,-2911417,0,112,0,0⟩,332,0⟩]

def line72 : List Entry := [
  ⟨[.four,.swap,.four],⟨34921006,20914220,10632945,16,0,2088801⟩,28,0⟩,
  ⟨[.tri,.swap],⟨9505402,-1445894,0,20,5351356,0⟩,34,0⟩,
  ⟨[.four,.four,.tri],⟨-29994347,4579407,0,19,228,0⟩,24,0⟩,
  ⟨[.swap],⟨0,0,0,0,426,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,351,0⟩,0,0⟩,
  ⟨[],⟨4708985,20029871,0,27,0,0⟩,25,0⟩]

def line73 : List Entry := [
  ⟨[.four,.swap,.four],⟨46,55574678,3119857,5,55,11256868⟩,8,0⟩,
  ⟨[.tri,.swap],⟨140,-11170309,0,5,20957740,0⟩,10,0⟩,
  ⟨[.four,.four,.tri],⟨-29668218,3331247,0,8,12,0⟩,8,0⟩,
  ⟨[.swap],⟨0,0,0,0,223,0⟩,0,0⟩,
  ⟨[],⟨5252727,-1280118,0,5,0,0⟩,12,0⟩]

def line74 : List Entry := [
  ⟨[.four,.swap],⟨94,18463825,7623597,5,506,35979558⟩,19,0⟩,
  ⟨[.four,.swap,.four],⟨15791983,19147237,0,7,8,51⟩,8,0⟩,
  ⟨[.four,.four,.tri],⟨-38604140,7028132,0,12,38,0⟩,8,0⟩,
  ⟨[.swap],⟨0,0,0,0,100,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,409,0⟩,0,0⟩,
  ⟨[],⟨5890314,-13558372,0,5,0,0⟩,21,0⟩]

def line75 : List Entry := [
  ⟨[.four,.tri,.swap],⟨-58674646,17134906,16594802,7,10,8363073⟩,9,0⟩,
  ⟨[.swap],⟨77,19920491,0,5,15185788,0⟩,8,0⟩,
  ⟨[.tri,.swap],⟨6369780,835910,0,5,24949100,0⟩,11,0⟩,
  ⟨[.four,.tri,.tri],⟨0,0,0,0,10446111,0⟩,0,0⟩,
  ⟨[],⟨34847662,-7168411,0,4,0,0⟩,12,0⟩]

def line76 : List Entry := [
  ⟨[.four,.tri],⟨8496166,3467534,21341770,10,0,21347688⟩,22,0⟩,
  ⟨[.swap],⟨38431459,-24224477,0,11,13036546,0⟩,22,0⟩,
  ⟨[.four,.tri,.tri],⟨-27957913,-10543647,0,14,55,0⟩,22,0⟩,
  ⟨[.tri,.swap],⟨0,0,0,0,175,0⟩,0,0⟩,
  ⟨[],⟨99,26861130,0,15,0,0⟩,58,0⟩]

def line77 : List Entry := [
  ⟨[.four,.tri],⟨9245929,33054670,15139337,5,9,12329713⟩,7,0⟩,
  ⟨[.swap],⟨16164563,35278703,0,4,86,0⟩,11,0⟩,
  ⟨[.four,.tri,.tri],⟨-14183336,-30602398,0,8,49,0⟩,6,0⟩,
  ⟨[.tri,.swap],⟨0,0,0,0,89203,0⟩,0,0⟩,
  ⟨[],⟨14202083,-12949856,0,4,0,0⟩,7,0⟩]

def line78 : List Entry := [
  ⟨[.swap],⟨85,28366535,1149303,9,35,0⟩,15,0⟩,
  ⟨[.tri,.swap],⟨4961657,-762779,0,12,10551090,0⟩,22,0⟩,
  ⟨[.four,.tri,.swap],⟨-57466527,29053707,0,25,96,0⟩,19,0⟩,
  ⟨[],⟨44826678,-30902082,0,13,0,0⟩,55,0⟩]

def line79 : List Entry := [
  ⟨[.swap],⟨15112514,14283288,6583135,26,152,0⟩,69,0⟩,
  ⟨[.tri,.swap],⟨14122322,-22064959,0,18,58,0⟩,47,0⟩,
  ⟨[],⟨18223229,-10825060,0,21,0,0⟩,150,0⟩,
  ⟨[.four,.tri,.swap],⟨-31000841,3940248,0,103,0,0⟩,42,0⟩]

def line80 : List Entry := [
  ⟨[.swap],⟨11692696,23650933,16396060,197,699,0⟩,908,0⟩,
  ⟨[.tri,.swap],⟨32721681,4582732,0,148,17870748,0⟩,3416,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,1140,0⟩,0,0⟩,
  ⟨[],⟨21277928,-7484434,0,1086,0,0⟩,511,0⟩,
  ⟨[.four,.tri,.swap],⟨-42581067,5756161,0,316,0,0⟩,484,0⟩]

def line81 : List Entry := [
  ⟨[.swap],⟨6905291,14131396,3031860,17,242,0⟩,28,0⟩,
  ⟨[.tri,.swap],⟨10905232,-14455839,0,17,2480408,0⟩,24,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,201,0⟩,0,0⟩,
  ⟨[],⟨28924003,-9121002,0,14,0,0⟩,34,0⟩,
  ⟨[.four,.tri,.swap],⟨-41635884,6492601,0,18,0,0⟩,35,0⟩]

def line82 : List Entry := [
  ⟨[.four,.swap],⟨15285644,6073537,13313500,78,703,311870⟩,292,0⟩,
  ⟨[.swap],⟨174,16875694,0,207633,2781348,0⟩,1071,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,744,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,1526622,0⟩,0,0⟩,
  ⟨[],⟨34662389,-25852088,0,65,0,0⟩,134,0⟩,
  ⟨[.four,.tri,.swap],⟨-21423759,-3502057,0,1875,0,0⟩,315,0⟩]

def line83 : List Entry := [
  ⟨[.swap],⟨169,-24564545,1942508,3,17781620,0⟩,4,0⟩,
  ⟨[.tri,.swap],⟨27,-3775712,0,2,6996,0⟩,5,0⟩,
  ⟨[.tri,.four,.tri],⟨65,10929787,0,2,101,0⟩,6,0⟩,
  ⟨[.four,.tri,.swap],⟨-12932754,47009481,0,4,21,0⟩,3,0⟩]

def line84 : List Entry := [
  ⟨[.swap],⟨395,759790,9317347,18,1035593,0⟩,20,0⟩,
  ⟨[.tri,.swap],⟨17842708,-12975187,0,13,1220349,0⟩,39,0⟩,
  ⟨[.tri,.four,.tri],⟨1581786,-1501537,0,9,48,0⟩,21,0⟩,
  ⟨[.four,.tri,.swap],⟨1612344,5971859,0,26,0,0⟩,30,0⟩]

def line85 : List Entry := [
  ⟨[.swap,.four],⟨8112,4241341,21670935,3262,0,17405⟩,31253,0⟩,
  ⟨[.swap],⟨4592147,2046389,0,7138,26586,0⟩,9265,0⟩,
  ⟨[.tri,.swap],⟨23299494,7960437,0,5519,29195124,0⟩,21034,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,2043307,0⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,5803,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-5089262,12820581,0,3967,0,0⟩,8453,0⟩]

def line86 : List Entry := [
  ⟨[.tri,.swap,.four],⟨39,20645993,10541357,4,64,7845215⟩,10,0⟩,
  ⟨[.tri,.swap],⟨19631795,-14808784,0,5,287,0⟩,7,0⟩,
  ⟨[.tri,.four,.tri],⟨65,-11147966,0,5,10,0⟩,9,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,275112,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-1399238,12559116,0,8,0,0⟩,6,0⟩]

def line87 : List Entry := [
  ⟨[.swap],⟨4473,12945275,19320645,145,534,0⟩,676,18092869⟩,
  ⟨[.four,.swap],⟨21166165,2941932,0,87,642,29380⟩,422,0⟩,
  ⟨[.swap,.four],⟨12940864,-7186222,0,88,0,7632⟩,381,0⟩,
  ⟨[.tri,.swap,.four],⟨0,0,0,0,0,23807⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,6347,0⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,4995,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,13421,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-10830134,10506431,0,600,0,0⟩,6838647,0⟩]

def line88 : List Entry := [
  ⟨[.four,.tri,.four],⟨-83222178,18536377,62454609,8107668,8420470,45369311⟩,226,0⟩,
  ⟨[.swap],⟨20602555,19974880,0,151,29976559,0⟩,1053290,0⟩,
  ⟨[.four,.tri,.swap],⟨0,0,0,0,28604960,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,10898794,0⟩,0,0⟩,
  ⟨[],⟨15213374,34894466,0,309,0,0⟩,377,0⟩,
  ⟨[.tri,.swap],⟨68299724,-1232035,0,111,0,0⟩,5648812,0⟩]

def line89 : List Entry := [
  ⟨[.four,.tri,.four],⟨-24260160,12767755,6660317,51,70,140⟩,37,0⟩,
  ⟨[.swap],⟨604,10724757,0,23,17454907,0⟩,284,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,122,0⟩,0,0⟩,
  ⟨[],⟨81,8757070,0,21,0,0⟩,50,0⟩,
  ⟨[.tri,.swap],⟨23454495,400411,0,23,0,0⟩,94,0⟩]

def line90 : List Entry := [
  ⟨[.four,.tri,.four],⟨-28697182,33859347,6527806,10,48,127⟩,8,0⟩,
  ⟨[.swap],⟨61,-22734185,0,7,20,0⟩,18,0⟩,
  ⟨[.four,.tri],⟨67,17785274,0,6,45016195,0⟩,16,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,47,0⟩,0,0⟩,
  ⟨[],⟨66,-7905084,0,5,0,0⟩,13,0⟩]

def line91 : List Entry := [
  ⟨[.four,.swap,.four],⟨11220042,16525510,44712679,5288,0,29606070⟩,779,0⟩,
  ⟨[.four,.tri,.swap],⟨-51745851,30437944,0,17591485,12447150,0⟩,1314,0⟩,
  ⟨[.swap],⟨0,0,0,0,4844960,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,1246,0⟩,0,0⟩,
  ⟨[],⟨54122001,-9122344,0,572,0,0⟩,2225,0⟩,
  ⟨[.tri,.swap],⟨39842319,22077404,0,865,0,0⟩,1220,0⟩]

def line92 : List Entry := [
  ⟨[.four,.swap,.four],⟨933681,18682277,5042573,46,0,1038532⟩,349,0⟩,
  ⟨[.four,.four,.tri],⟨-5776387,11839885,0,51,344,0⟩,161,0⟩,
  ⟨[.swap],⟨0,0,0,0,898981,0⟩,0,0⟩,
  ⟨[],⟨15505100,-14848868,0,63,0,0⟩,128,0⟩,
  ⟨[.tri,.swap],⟨5365,8514187,0,51,0,0⟩,83,0⟩]

def line93 : List Entry := [
  ⟨[.four,.swap,.four],⟨6451880,13438535,10053079,43,0,6326707⟩,219,0⟩,
  ⟨[.four,.tri],⟨309,13876276,0,83,1034,0⟩,156,0⟩,
  ⟨[.four,.four,.tri],⟨-14482044,4259355,0,697,158,0⟩,85,0⟩,
  ⟨[.swap],⟨0,0,0,0,219,0⟩,0,0⟩,
  ⟨[],⟨26833281,-3845499,0,51,0,0⟩,167,0⟩]

def line94 : List Entry := [
  ⟨[.four,.swap,.four],⟨3328474,29128398,31859514,5696064,23925868,31219139⟩,12859607,0⟩,
  ⟨[.four,.tri,.swap],⟨-34903202,-4773937,0,136,233,0⟩,69,0⟩,
  ⟨[.swap],⟨0,0,0,0,515810,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,190,0⟩,0,0⟩,
  ⟨[],⟨38996329,7078860,0,89,0,0⟩,97,0⟩,
  ⟨[.tri,.swap],⟨2480,4868390,0,66,0,0⟩,1116,0⟩]

def line95 : List Entry := [
  ⟨[.four,.swap,.four],⟨84,25605131,1168816,11,28,42⟩,26,0⟩,
  ⟨[.four,.four,.tri],⟨-1157648,-29470675,0,17,35,0⟩,23,0⟩,
  ⟨[.swap],⟨0,0,0,0,38,0⟩,0,0⟩,
  ⟨[],⟨4078948,16017496,0,11,0,0⟩,52,0⟩,
  ⟨[.tri,.swap],⟨362,-1927422,0,13,0,0⟩,23,0⟩]

def line96 : List Entry := [
  ⟨[.four,.swap,.four],⟨2322269,11248676,20698441,4405,9124,3499536⟩,5118,0⟩,
  ⟨[.four,.swap],⟨6649,24764304,0,2568,0,9958981⟩,4772653,0⟩,
  ⟨[.four,.four,.tri],⟨-12084241,-6996311,0,4089,11166776,0⟩,5771,0⟩,
  ⟨[.swap],⟨0,0,0,0,22725,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,6022932,0⟩,0,0⟩,
  ⟨[],⟨26002956,-3154833,0,3481,0,0⟩,29306,0⟩]

def line97 : List Entry := [
  ⟨[.swap],⟨29227505,20711002,42461501,38,38739863,0⟩,413,0⟩,
  ⟨[.four,.tri,.swap],⟨-88210241,29171398,0,117,581,0⟩,85,0⟩,
  ⟨[.four,.tri,.tri],⟨0,0,0,0,14274802,0⟩,0,0⟩,
  ⟨[],⟨41616400,17797988,0,170,0,0⟩,231,0⟩,
  ⟨[.tri,.swap],⟨70503773,-6225751,0,53,0,0⟩,125,0⟩]

def line98 : List Entry := [
  ⟨[.swap],⟨11923900,5114627,8655508,120,16280987,0⟩,338,0⟩,
  ⟨[.four,.tri,.tri],⟨-34915781,9980632,0,73,4728419,0⟩,249,0⟩,
  ⟨[],⟨1032,29607756,0,68,0,0⟩,119,0⟩,
  ⟨[.tri,.swap],⟨23619227,-14676756,0,106,0,0⟩,73,0⟩]

def line99 : List Entry := [
  ⟨[.swap],⟨4568712,9189165,13286071,13,52,0⟩,32,0⟩,
  ⟨[.four,.tri],⟨29365558,10393956,0,21,2503407,0⟩,63,0⟩,
  ⟨[.four,.tri,.tri],⟨-20062152,11177837,0,22,12011666,0⟩,22,0⟩,
  ⟨[],⟨4827753,-3225810,0,14,0,0⟩,28,0⟩]

def line100 : List Entry := [
  ⟨[.swap],⟨1041,1088035,15122488,14,7473870,0⟩,138,0⟩,
  ⟨[.four,.tri,.swap],⟨-11715916,-15921987,0,17,30,0⟩,25,0⟩,
  ⟨[],⟨42046710,-13781881,0,13,0,0⟩,27,0⟩,
  ⟨[.tri,.swap],⟨221,19849469,0,11,0,0⟩,45,0⟩]

def line101 : List Entry := [
  ⟨[.swap],⟨6358628,-5383261,1748393,35,203,0⟩,135,0⟩,
  ⟨[],⟨11017660,-2531644,0,23,0,0⟩,44,0⟩,
  ⟨[.tri,.swap],⟨156,-5432307,0,44,0,0⟩,37,0⟩,
  ⟨[.four,.tri,.swap],⟨-13005997,7915357,0,24,0,0⟩,49,0⟩]

def line102 : List Entry := [
  ⟨[.swap],⟨10268464,8572562,10757583,10,19,0⟩,16,0⟩,
  ⟨[.four,.tri],⟨1321772,16509580,0,11,27,0⟩,21,0⟩,
  ⟨[],⟨1423168,-1041717,0,8,0,0⟩,16,0⟩,
  ⟨[.four,.tri,.swap],⟨13880412,-13547468,0,16,0,0⟩,18,0⟩]

def line103 : List Entry := [
  ⟨[.swap],⟨477,24598189,26152895,482,2401,0⟩,1022,0⟩,
  ⟨[.four,.tri,.swap],⟨-36775900,-16760219,0,166,50576,0⟩,552,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,21211996,0⟩,0,0⟩,
  ⟨[],⟨58310876,-5850886,0,104,0,0⟩,831,0⟩,
  ⟨[.tri,.swap],⟨22560727,31809388,0,122,0,0⟩,18250,0⟩]

def line104 : List Entry := [
  ⟨[.swap],⟨1485,18584149,4236354,85,732,0⟩,2218756,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,569918,0⟩,0,0⟩,
  ⟨[],⟨17659022,3312708,0,40,0,0⟩,59,0⟩,
  ⟨[.tri,.swap],⟨5905699,7482171,0,101,0,0⟩,8038613,0⟩,
  ⟨[.four,.tri,.swap],⟨-23803682,-7120981,0,71,0,0⟩,126,0⟩]

def line105 : List Entry := [
  ⟨[.four],⟨6689,22732652,18418591,5829,0,2316162⟩,99903,0⟩,
  ⟨[.four,.tri],⟨5423713,11886071,0,9839,42928,0⟩,14010,0⟩,
  ⟨[.swap],⟨0,0,0,0,81833,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,9770315,0⟩,0,0⟩,
  ⟨[],⟨28669149,-7306851,0,7841,0,0⟩,32840,0⟩,
  ⟨[.four,.tri,.swap],⟨-435372,-9836089,0,11525,0,0⟩,11032,0⟩]

def line106 : List Entry := [
  ⟨[.swap],⟨29577310,-26888998,25084839,14,34803844,0⟩,153,0⟩,
  ⟨[.tri,.four,.tri],⟨44,59851258,0,20,18989758,0⟩,51,0⟩,
  ⟨[.four,.tri,.swap],⟨-25375989,5746260,0,39,4716043,0⟩,34,0⟩,
  ⟨[.tri,.swap],⟨746,19640053,0,38,0,0⟩,41,0⟩]

def line107 : List Entry := [
  ⟨[.swap],⟨6660983,-10122427,4077862,75,5466441,0⟩,146,0⟩,
  ⟨[.tri,.four,.tri],⟨133,16116017,0,89,289,0⟩,190,0⟩,
  ⟨[.tri,.swap],⟨10158244,6074588,0,17,0,0⟩,38,0⟩,
  ⟨[.four,.tri,.swap],⟨-12091975,11518401,0,56,0,0⟩,26,0⟩]

def line108 : List Entry := [
  ⟨[.swap,.four],⟨14574,14537732,19837029,9902,0,5186546⟩,12552,0⟩,
  ⟨[.swap],⟨16102388,-1393456,0,3071,11812915,0⟩,4907710,0⟩,
  ⟨[.four,.tri],⟨13050203,-3485452,0,13002,754719,0⟩,13639,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,2433955,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-4747089,18113673,0,4887,0,0⟩,34624,0⟩]

def line109 : List Entry := [
  ⟨[.tri,.swap,.four],⟨46,42629211,31031507,6,22,33880362⟩,16,0⟩,
  ⟨[.tri,.four,.tri],⟨40055972,20147334,0,6,45,0⟩,14,0⟩,
  ⟨[.four,.tri,.swap],⟨-40368255,9950819,0,9,38,0⟩,7,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,44010308,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨168,1756897,0,5,0,0⟩,14,0⟩]

def line110 : List Entry := [
  ⟨[.tri,.swap,.four],⟨243590,9211192,14146090,13,55,758⟩,34,0⟩,
  ⟨[.tri,.four,.tri],⟨1410,8352691,0,17,21,0⟩,16,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,1201,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨32923729,-7535793,0,11,0,0⟩,17,0⟩,
  ⟨[.four,.tri,.swap],⟨2194326,-7970154,0,40,0,0⟩,21,0⟩]

def line111 : List Entry := [
  ⟨[.swap],⟨8274994,13119979,38942292,1220,958529,0⟩,11165777,24616079⟩,
  ⟨[.swap,.four],⟨5221017,18051438,0,1514,0,5287278⟩,945594,0⟩,
  ⟨[.four,.swap],⟨33587724,10062130,0,1497,0,9094465⟩,26284,0⟩,
  ⟨[.tri,.swap,.four],⟨0,0,0,0,0,1240258⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,741482,0⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,1428797,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,1459688,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-6936213,23360934,0,1180,0,0⟩,242085,0⟩]

def line112 : List Entry := [
  ⟨[.four,.tri,.tri],⟨-35646884,20311833,14413974,87,75,109077⟩,47,0⟩,
  ⟨[.tri],⟨202,4484728,0,234,18668639,0⟩,64,0⟩,
  ⟨[.four,.tri,.swap],⟨0,0,0,0,28410333,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨24493102,100000000,0,28,0,0⟩,72,0⟩,
  ⟨[],⟨0,-94232901,0,0,0,0⟩,0,0⟩]

def line113 : List Entry := [
  ⟨[.four,.tri,.four],⟨-60655527,38187850,13084288,164,130,5906148⟩,127,0⟩,
  ⟨[.swap],⟨105,9520157,0,75,336,0⟩,146,0⟩,
  ⟨[.tri],⟨0,0,0,0,27909437,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,1337,0⟩,0,0⟩,
  ⟨[],⟨29122265,-7702242,0,183,0,0⟩,103,0⟩,
  ⟨[.tri,.swap],⟨29688492,9148758,0,63,0,0⟩,737379,0⟩]

def line114 : List Entry := [
  ⟨[.four,.swap,.tri],⟨86,3243461,8712674,135,0,7748968⟩,311,0⟩,
  ⟨[.four,.tri,.swap],⟨-12781794,15403486,0,96,11247405,0⟩,204,0⟩,
  ⟨[.tri],⟨0,0,0,0,6182146,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨9383875,100000000,0,71,0,0⟩,329,0⟩,
  ⟨[],⟨0,-79137247,0,0,0,0⟩,0,0⟩]

def line115 : List Entry := [
  ⟨[.four,.swap,.four],⟨69,1770470,16444104,766584,0,328⟩,252,0⟩,
  ⟨[.four,.four,.tri],⟨-9588840,10170143,0,129,330,0⟩,224,0⟩,
  ⟨[.swap],⟨0,0,0,0,1145,0⟩,0,0⟩,
  ⟨[.tri],⟨0,0,0,0,1609631,0⟩,0,0⟩,
  ⟨[],⟨17738243,4554238,0,69,0,0⟩,3296769,0⟩,
  ⟨[.tri,.swap],⟨16712379,13454739,0,149,0,0⟩,10841296,0⟩]

def line116 : List Entry := [
  ⟨[.four,.swap,.four],⟨135,-12335705,19177432,5114932,0,738⟩,219,0⟩,
  ⟨[.four,.tri],⟨3340750,33220878,0,205,406,0⟩,238,0⟩,
  ⟨[.four,.four,.tri],⟨8704284,16504637,0,130,174,0⟩,224,0⟩,
  ⟨[.swap],⟨0,0,0,0,1792147,0⟩,0,0⟩,
  ⟨[.tri],⟨0,0,0,0,28160299,0⟩,0,0⟩,
  ⟨[],⟨2618826,18515074,0,97,0,0⟩,240,0⟩]

def line117 : List Entry := [
  ⟨[.four,.swap,.tri],⟨14,-596743,7267988,30,30,9223435⟩,24,0⟩,
  ⟨[.four,.tri,.swap],⟨-27876029,15313055,0,100,4935434,0⟩,26,0⟩,
  ⟨[.tri],⟨0,0,0,0,176,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨31886715,93762147,0,20,0,0⟩,60,0⟩,
  ⟨[],⟨0,-100000000,0,0,0,0⟩,0,0⟩]

def line118 : List Entry := [
  ⟨[.four,.swap,.four],⟨26,9228152,2236346,3637440,448,6690908⟩,418,0⟩,
  ⟨[.four,.four,.tri],⟨-12384452,-5853160,0,110,3560648,0⟩,445,0⟩,
  ⟨[.swap],⟨0,0,0,0,332,0⟩,0,0⟩,
  ⟨[.tri],⟨0,0,0,0,2936,0⟩,0,0⟩,
  ⟨[],⟨5789,7143538,0,109,0,0⟩,329,0⟩,
  ⟨[.tri,.swap],⟨5346834,-10269791,0,1777,0,0⟩,618,0⟩]

def line119 : List Entry := [
  ⟨[.four],⟨7,-1080681,9053981,63,76,37008502⟩,64,0⟩,
  ⟨[.four,.swap,.four],⟨0,0,0,0,150,305⟩,0,0⟩,
  ⟨[.four,.tri],⟨5705985,13501427,0,21,99,0⟩,44,0⟩,
  ⟨[.four,.four,.tri],⟨-25671410,23765602,0,69,55,0⟩,46,0⟩,
  ⟨[.swap],⟨0,0,0,0,92,0⟩,0,0⟩,
  ⟨[],⟨5590784,-6843293,0,27,0,0⟩,48,0⟩]

def line120 : List Entry := [
  ⟨[.tri],⟨201364,1023720,1762722,20,20693182,0⟩,26,0⟩,
  ⟨[.four,.tri,.tri],⟨-38919735,6252925,0,31,344,0⟩,33,0⟩,
  ⟨[.tri,.swap],⟨22431528,100000000,0,13,0,0⟩,29,0⟩,
  ⟨[],⟨0,-83863014,0,0,0,0⟩,0,0⟩]

def line121 : List Entry := [
  ⟨[.tri],⟨54,-11808738,7010842,4337885,86,0⟩,155,0⟩,
  ⟨[.tri,.swap],⟨25006919,100000000,0,347,0,0⟩,89,0⟩,
  ⟨[.four,.tri,.swap],⟨-11727977,-4888306,0,2196789,0,0⟩,51,0⟩,
  ⟨[],⟨0,-91581727,0,0,0,0⟩,0,0⟩]

def line122 : List Entry := [
  ⟨[.swap],⟨26,-26454704,16899997,4913666,71,0⟩,108,0⟩,
  ⟨[.four,.tri],⟨24165780,3485686,0,51,2299507,0⟩,153,0⟩,
  ⟨[.tri],⟨0,0,0,0,231,0⟩,0,0⟩,
  ⟨[],⟨20797373,14944185,0,70,0,0⟩,55,0⟩,
  ⟨[.four,.tri,.swap],⟨-8207386,7688285,0,110,0,0⟩,80,0⟩]

def line123 : List Entry := [
  ⟨[.tri],⟨7,7991770,1676489,13173794,103,0⟩,31,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,79,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨4898836,99047454,0,96,0,0⟩,100,0⟩,
  ⟨[.four,.tri,.swap],⟨-9271061,-2685608,0,80,0,0⟩,78,0⟩,
  ⟨[],⟨0,-100000000,0,0,0,0⟩,0,0⟩]

def line124 : List Entry := [
  ⟨[.four],⟨25,-4609498,5895063,10134416,183,125205⟩,158,0⟩,
  ⟨[.four,.tri],⟨6788129,-7551896,0,31,283,0⟩,104,0⟩,
  ⟨[.swap],⟨0,0,0,0,244,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,860,0⟩,0,0⟩,
  ⟨[],⟨10264454,-10638336,0,30,0,0⟩,144,0⟩,
  ⟨[.four,.tri,.swap],⟨-9029680,8351993,0,86,0,0⟩,105,0⟩]

def line125 : List Entry := [
  ⟨[.tri,.four],⟨16219401,99647905,7818020,25,0,18365⟩,50,0⟩,
  ⟨[.tri],⟨1264002,-14128755,0,90,211,0⟩,84,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,3748621,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-1705812,14244024,0,53,0,0⟩,31,0⟩,
  ⟨[],⟨0,-100000000,0,0,0,0⟩,0,0⟩]

def line126 : List Entry := [
  ⟨[.tri],⟨284,-13138517,5493939,149,242,0⟩,395,1530646⟩,
  ⟨[.tri,.four],⟨15094384,96573886,0,88,0,1205⟩,193,0⟩,
  ⟨[.four],⟨0,0,0,0,0,2748723⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,1175,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,1512279,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-7155583,16494624,0,173,0,0⟩,687,0⟩,
  ⟨[],⟨0,-100000000,0,0,0,0⟩,0,0⟩]

def line127 : List Entry := [
  ⟨[.four,.tri,.swap],⟨-9626609,-1462794,8084132,1210,3465107,0⟩,248,0⟩,
  ⟨[.tri,.swap],⟨18604730,100000000,0,274,0,0⟩,7766126,0⟩,
  ⟨[],⟨0,-100000000,0,0,0,0⟩,0,0⟩,
  ⟨[.swap],⟨0,5726918,0,0,0,0⟩,0,0⟩]

def line128 : List Entry := [
  ⟨[.four,.tri,.tri],⟨-18868812,-1928438,4250366,1158,3766299,0⟩,393,0⟩,
  ⟨[.swap],⟨11650227,100000000,0,253,0,0⟩,3666833,0⟩,
  ⟨[.tri,.swap],⟨199,5511810,0,79,0,0⟩,10409863,0⟩,
  ⟨[],⟨0,-96073469,0,0,0,0⟩,0,0⟩]

def line129 : List Entry := [
  ⟨[.four,.tri],⟨94,25859433,6489407,16,40977179,0⟩,90,0⟩,
  ⟨[.four,.tri,.tri],⟨-27188201,-602259,0,56,232,0⟩,22,0⟩,
  ⟨[.swap],⟨2433895,84936000,0,13,0,0⟩,161,0⟩,
  ⟨[],⟨0,-100000000,0,0,0,0⟩,0,0⟩]

def line130 : List Entry := [
  ⟨[.four,.four,.tri],⟨-783056,829158,1975771,113,36,0⟩,38,0⟩,
  ⟨[],⟨5719679,6492914,0,44,0,0⟩,43,0⟩,
  ⟨[.tri,.swap],⟨2475,95507243,0,30,0,0⟩,112,0⟩,
  ⟨[.swap],⟨0,-100000000,0,0,0,0⟩,0,0⟩]

def line131 : List Entry := [
  ⟨[.four,.tri],⟨118,19086437,2851627,23,187,0⟩,67,0⟩,
  ⟨[.four,.four,.tri],⟨-11016793,-22870188,0,2456439,4753373,0⟩,146,0⟩,
  ⟨[],⟨1344,6699258,0,87,0,0⟩,71,0⟩,
  ⟨[.swap],⟨11793683,-11725867,0,49,0,0⟩,104,0⟩]

def line132 : List Entry := [
  ⟨[.four,.swap],⟨11815919,100000000,11231964,50,0,8888502⟩,106,0⟩,
  ⟨[.four,.four,.tri],⟨-25851932,11134347,0,82,192,0⟩,35,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,25653796,0⟩,0,0⟩,
  ⟨[],⟨65,-12776673,0,38,0,0⟩,7573136,0⟩,
  ⟨[.swap],⟨0,-82529783,0,0,0,0⟩,0,0⟩]

def line133 : List Entry := [
  ⟨[.tri,.swap],⟨2663189,100000000,713610,12,0,0⟩,74,0⟩,
  ⟨[.four,.tri,.swap],⟨-3152299,5746169,0,39,0,0⟩,2273036,0⟩,
  ⟨[],⟨0,-100000000,0,0,0,0⟩,0,0⟩,
  ⟨[.swap],⟨0,-3813316,0,0,0,0⟩,0,0⟩]

def line134 : List Entry := [
  ⟨[.four,.tri],⟨295,5093558,2725950,18,49,0⟩,60,0⟩,
  ⟨[.swap],⟨405,100000000,0,25,0,0⟩,3524389,0⟩,
  ⟨[.four,.tri,.swap],⟨3289616,-4339949,0,17,0,0⟩,34,0⟩,
  ⟨[],⟨0,-98449620,0,0,0,0⟩,0,0⟩]

def line135 : List Entry := [
  ⟨[.four,.swap],⟨6038875,100000000,11031977,60,0,230593⟩,318,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,5919,0⟩,0,0⟩,
  ⟨[],⟨19189606,-3708266,0,75,0,0⟩,1984513,0⟩,
  ⟨[.four,.tri,.swap],⟨129652,-6283961,0,270,0,0⟩,276,0⟩,
  ⟨[.swap],⟨0,-96812507,0,0,0,0⟩,0,0⟩]

def line136 : List Entry := [
  ⟨[.tri,.swap],⟨19670087,100000000,10508979,264,0,0⟩,4882611,7945562⟩,
  ⟨[.four],⟨0,4447815,0,0,0,1847488⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,918171,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-8992027,8618463,0,574,0,0⟩,154,0⟩,
  ⟨[],⟨0,-100000000,0,0,0,0⟩,0,0⟩]

def line137 : List Entry := [
  ⟨[.four,.tri,.swap],⟨-19062687,32236343,7093010,16,11,38⟩,10,37183734⟩,
  ⟨[.tri,.swap],⟨-391115,2053492,0,17,26,94⟩,10,0⟩,
  ⟨[.four,.tri,.four],⟨0,0,0,0,37,1833⟩,0,0⟩,
  ⟨[.swap],⟨101,-48945,0,8,66,0⟩,27,0⟩,
  ⟨[.four,.four],⟨0,0,0,0,0,108⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,49,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,92,0⟩,0,0⟩,
  ⟨[],⟨52,403107,0,6,0,0⟩,13,0⟩]

def line138 : List Entry := [
  ⟨[.four,.tri,.swap],⟨79040245,100000000,12689511,401,0,4248⟩,331,4584017⟩,
  ⟨[.four,.tri,.four],⟨0,0,0,0,674,1039⟩,0,0⟩,
  ⟨[.four,.four],⟨-100000000,-81345223,0,0,0,93396⟩,0,0⟩,
  ⟨[.swap],⟨17285759,1886503,0,189,11202382,0⟩,1274,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,594,0⟩,0,0⟩,
  ⟨[],⟨19508871,1425197,0,204,0,0⟩,570,0⟩]

def line139 : List Entry := [
  ⟨[.four,.swap],⟨-25432953,17547046,9817416,35,28,0⟩,34,8474522⟩,
  ⟨[.four,.four,.swap],⟨9709910,843769,0,47,67,470154⟩,36,0⟩,
  ⟨[.tri],⟨246,-21812605,0,24,0,12421368⟩,32,0⟩,
  ⟨[.four,.swap,.four],⟨0,0,0,0,0,15066430⟩,0,0⟩,
  ⟨[.swap],⟨0,0,0,0,104,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,892,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,93,0⟩,0,0⟩,
  ⟨[],⟨3832451,29586821,0,34,0,0⟩,51,0⟩]

def line140 : List Entry := [
  ⟨[.four,.swap],⟨-19494856,16526297,16620927,793,544,0⟩,464,7833220⟩,
  ⟨[.tri],⟨14541539,-19054575,0,228,0,7272879⟩,4319,0⟩,
  ⟨[.four,.tri,.four],⟨-8020192,-5752676,0,294,0,1888064⟩,429,0⟩,
  ⟨[.four,.four],⟨0,0,0,0,0,5001⟩,0,0⟩,
  ⟨[.swap],⟨0,0,0,0,1549655,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,325392,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,4586,0⟩,0,0⟩,
  ⟨[],⟨28017493,35898784,0,172,0,0⟩,7622981,0⟩]

def line141 : List Entry := [
  ⟨[.four,.swap],⟨-34758814,35043027,21949654,2361,131,0⟩,93,38091653⟩,
  ⟨[.four,.four],⟨0,0,0,0,121,2733543⟩,0,0⟩,
  ⟨[.tri],⟨11364503,-10329686,0,45,0,14889⟩,145,0⟩,
  ⟨[.four,.tri,.four],⟨657900,-20445139,0,82,0,2210145⟩,79,0⟩,
  ⟨[.swap],⟨0,0,0,0,15283781,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,2605059,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,1613903,0⟩,0,0⟩,
  ⟨[],⟨15055338,31774800,0,36,0,0⟩,59,0⟩]

def line142 : List Entry := [
  ⟨[.four,.swap],⟨-28212288,18876852,17793845,292,137,0⟩,102,25519691⟩,
  ⟨[.four,.swap,.four],⟨34881869,18622561,0,74,277,10950315⟩,351,0⟩,
  ⟨[.four,.four,.swap],⟨-11209463,18710898,0,86,0,1915⟩,69,0⟩,
  ⟨[.tri],⟨0,0,0,0,0,1665080⟩,0,0⟩,
  ⟨[.swap],⟨0,0,0,0,7709883,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,178,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,106,0⟩,0,0⟩,
  ⟨[],⟨3175967,6701836,0,36,0,0⟩,144,0⟩]

def line143 : List Entry := [
  ⟨[.four,.swap],⟨-13561736,32808531,7017289,7,14,41⟩,10,38481472⟩,
  ⟨[.four,.swap,.four],⟨88,-7414277,0,6,20,42⟩,11,0⟩,
  ⟨[.four,.four],⟨0,0,0,0,45,3398015⟩,0,0⟩,
  ⟨[.tri],⟨0,0,0,0,0,311⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨-10780476,15748139,0,9,16,0⟩,11,0⟩,
  ⟨[.swap],⟨0,0,0,0,37,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,90,0⟩,0,0⟩,
  ⟨[],⟨5182,-3389712,0,7,0,0⟩,15,0⟩]

def line144 : List Entry := [
  ⟨[.tri,.swap],⟨-2582901,29217942,3664606,8,15,14108788⟩,12,0⟩,
  ⟨[.four,.tri,.swap],⟨-5018382,30039647,0,7,43,2651793⟩,8,0⟩,
  ⟨[.swap],⟨1833,-17333847,0,5,53,0⟩,12,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,68,0⟩,0,0⟩,
  ⟨[.four,.tri,.tri],⟨0,0,0,0,58,0⟩,0,0⟩,
  ⟨[],⟨91,2554118,0,6,0,0⟩,10,0⟩]

def line145 : List Entry := [
  ⟨[.tri,.swap],⟨-6170725,16598823,6835673,52,147,381⟩,147,0⟩,
  ⟨[.four,.tri,.swap],⟨-9102403,19179029,0,335,0,1072952⟩,138,0⟩,
  ⟨[.swap],⟨7815685,-10563068,0,56,1143029,0⟩,411,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,1738,0⟩,0,0⟩,
  ⟨[.four,.tri,.tri],⟨0,0,0,0,941821,0⟩,0,0⟩,
  ⟨[],⟨21385332,9260705,0,199,0,0⟩,163,0⟩]

def line146 : List Entry := [
  ⟨[.tri,.swap],⟨-23148649,38900421,5935573,49,87,9480800⟩,64,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,803,18350052⟩,0,0⟩,
  ⟨[.swap],⟨1464,-7098800,0,53,399,0⟩,144,0⟩,
  ⟨[.four,.tri,.tri],⟨-2338362,2620985,0,54,528781,0⟩,125,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,813,0⟩,0,0⟩,
  ⟨[],⟨11962117,-10517201,0,38,0,0⟩,195,0⟩]

def line147 : List Entry := [
  ⟨[.tri,.swap],⟨18504947,-7279625,9230438,6,34,6090672⟩,8,0⟩,
  ⟨[.swap],⟨169,-5383603,0,5,20,0⟩,14,0⟩,
  ⟨[.four,.tri,.swap],⟨-6327467,21990361,0,7,602,0⟩,9,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,47,0⟩,0,0⟩,
  ⟨[],⟨4807021,9215563,0,5,0,0⟩,8,0⟩]

def line148 : List Entry := [
  ⟨[.tri,.swap],⟨4969356,-17081601,9570090,8340446,64,10047004⟩,31,0⟩,
  ⟨[.swap],⟨2276004,-5616908,0,48,509,0⟩,71,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,202,0⟩,0,0⟩,
  ⟨[],⟨872137,15727629,0,88,0,0⟩,94,0⟩,
  ⟨[.four,.tri,.swap],⟨338272,-3837846,0,129,0,0⟩,30,0⟩]

def line149 : List Entry := [
  ⟨[.tri,.swap],⟨-20847035,17179657,15520348,991,9516320,29466267⟩,538,0⟩,
  ⟨[.swap],⟨11739237,-15503347,0,331,305043,0⟩,4203908,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,4894669,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,18073105,0⟩,0,0⟩,
  ⟨[],⟨16044156,-1489258,0,356,0,0⟩,815,0⟩,
  ⟨[.four,.tri,.swap],⟨-34601444,20921632,0,775,0,0⟩,4035,0⟩]

def line150 : List Entry := [
  ⟨[.tri,.swap],⟨-11090591,11380486,9323360,219,14630,22558875⟩,325,0⟩,
  ⟨[.swap],⟨3508053,359399,0,224,867,0⟩,821,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,3193,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,1647424,0⟩,0,0⟩,
  ⟨[],⟨9522830,18264611,0,214,0,0⟩,5015712,0⟩,
  ⟨[.four,.tri,.swap],⟨-11191596,7546851,0,186,0,0⟩,3317410,0⟩]

def line151 : List Entry := [
  ⟨[.tri,.swap],⟨-15623952,31640292,19292056,141,162,8676865⟩,63,0⟩,
  ⟨[.four],⟨435,-11553494,0,75,0,13899281⟩,98,0⟩,
  ⟨[.swap],⟨0,0,0,0,260,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,441,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,15098819,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,285,0⟩,0,0⟩,
  ⟨[],⟨18686255,-10058700,0,31,0,0⟩,65,0⟩,
  ⟨[.four,.tri,.swap],⟨7490816,16453106,0,38,0,0⟩,81,0⟩]

def line152 : List Entry := [
  ⟨[.tri,.swap],⟨15406335,5145845,16125405,11,12,30382518⟩,9,0⟩,
  ⟨[.swap],⟨295,14053557,0,7,10529041,0⟩,14,0⟩,
  ⟨[.tri,.four,.tri],⟨22,4558299,0,5,4915239,0⟩,16,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,3171121,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-24091142,165858,0,20,0,0⟩,10,0⟩]

def line153 : List Entry := [
  ⟨[.tri,.swap],⟨-19289849,24154878,14193456,46,170,35989479⟩,57,0⟩,
  ⟨[.tri,.four],⟨0,0,0,0,96,2018⟩,0,0⟩,
  ⟨[.swap],⟨16737971,1599491,0,31,493,0⟩,226,0⟩,
  ⟨[.tri,.four,.tri],⟨18035,13871939,0,54,209,0⟩,81,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,5746136,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-3722015,-11770258,0,47,0,0⟩,448,0⟩]

def line154 : List Entry := [
  ⟨[.tri,.swap],⟨409916,-21141543,16539756,29,207,39972706⟩,11,0⟩,
  ⟨[.tri,.swap,.four],⟨60,22439152,0,8,25,22546576⟩,23,0⟩,
  ⟨[.tri,.four,.tri],⟨15133150,-7369669,0,7,40,0⟩,16,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,79,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,8086454,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-44799916,17749246,0,17,0,0⟩,9,0⟩]

def line155 : List Entry := [
  ⟨[.tri,.swap],⟨3931112,35242537,5416430,7,18,50⟩,13,40707332⟩,
  ⟨[.tri,.swap,.four],⟨5637942,-4588867,0,7,46,705⟩,14,0⟩,
  ⟨[.tri,.four],⟨0,0,0,0,47,440⟩,0,0⟩,
  ⟨[.four],⟨0,0,0,0,0,2139891⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨119,12433255,0,6,11,0⟩,10,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,189,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,687,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-38877574,-9052436,0,9,0,0⟩,8,0⟩]

def line156 : List Entry := [
  ⟨[.four,.tri,.swap],⟨-26988199,9695869,15761504,193371,156,0⟩,134,2900155⟩,
  ⟨[.tri],⟨11802663,-34057030,0,176,0,6056742⟩,201,0⟩,
  ⟨[.four,.four],⟨-25516292,-464489,0,200,0,356⟩,127,0⟩,
  ⟨[.four,.swap,.four],⟨0,0,0,0,0,14411132⟩,0,0⟩,
  ⟨[.swap],⟨0,0,0,0,881553,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,177,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,356,0⟩,0,0⟩,
  ⟨[],⟨55728449,14550608,0,64,0,0⟩,135,0⟩]

def line157 : List Entry := [
  ⟨[.four],⟨11264125,-25812540,5593349,1364927,0,0⟩,17168,2602250⟩,
  ⟨[.four,.tri,.four],⟨62404834,100000000,0,20206,0,663658⟩,3906,0⟩,
  ⟨[.four,.four],⟨-100000000,-96140683,0,0,0,1682509⟩,0,0⟩,
  ⟨[.swap],⟨0,0,0,0,12454,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,16404,0⟩,0,0⟩,
  ⟨[],⟨34407476,8996745,0,6143,0,0⟩,10369,0⟩]

def line158 : List Entry := [
  ⟨[.four,.swap,.tri],⟨38,-3062654,11256672,44,72,0⟩,65,17422763⟩,
  ⟨[.four,.four,.swap],⟨-17067596,20419277,0,107,30,178⟩,30,0⟩,
  ⟨[.tri,.swap],⟨-8138426,-4713640,0,30,0,634⟩,63,0⟩,
  ⟨[.four,.swap,.four],⟨0,0,0,0,0,8427328⟩,0,0⟩,
  ⟨[.swap],⟨0,0,0,0,3534813,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,138,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,179,0⟩,0,0⟩,
  ⟨[],⟨23961166,-1441562,0,23,0,0⟩,85,0⟩]

def line159 : List Entry := [
  ⟨[.four,.swap,.tri],⟨12622824,-4796178,12112862,2202,579,0⟩,655,4412747⟩,
  ⟨[.tri,.swap],⟨-16054199,5006075,0,1834,0,1776581⟩,564,0⟩,
  ⟨[.four,.tri,.four],⟨-19438237,9226709,0,758,0,997⟩,291,0⟩,
  ⟨[.four,.four],⟨0,0,0,0,0,11143⟩,0,0⟩,
  ⟨[.swap],⟨0,0,0,0,985,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,454,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,4544,0⟩,0,0⟩,
  ⟨[],⟨46937946,2203438,0,174,0,0⟩,1213,0⟩]

def line160 : List Entry := [
  ⟨[.four],⟨350,-28738795,11669887,32,0,139⟩,91,11223767⟩,
  ⟨[.four,.four],⟨2560446,14220508,0,30,86,429⟩,57,0⟩,
  ⟨[.four,.swap,.four],⟨0,0,0,0,243,1343⟩,0,0⟩,
  ⟨[.tri],⟨0,0,0,0,0,214⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨-30571581,12550909,0,82,1674949,0⟩,181,0⟩,
  ⟨[.swap],⟨0,0,0,0,183,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,142,0⟩,0,0⟩,
  ⟨[],⟨44283316,1776601,0,65,0,0⟩,255,0⟩]

def line161 : List Entry := [
  ⟨[.tri],⟨20783675,2804270,13783803,14,0,17722013⟩,46,0⟩,
  ⟨[.tri,.tri],⟨10247453,7740259,0,20,87,0⟩,52,0⟩,
  ⟨[.four,.tri,.swap],⟨-23338330,44574080,0,52,4023616,0⟩,25,0⟩,
  ⟨[.swap],⟨0,0,0,0,1653107,0⟩,0,0⟩,
  ⟨[.four,.tri,.tri],⟨0,0,0,0,383,0⟩,0,0⟩,
  ⟨[],⟨3367280,26705724,0,25,0,0⟩,38,0⟩]

def line162 : List Entry := [
  ⟨[.tri],⟨9536081,-20323116,15431260,85,0,8155769⟩,198,0⟩,
  ⟨[.tri,.tri],⟨20863338,5482331,0,106,103,0⟩,86,0⟩,
  ⟨[.four,.tri,.tri],⟨-5826904,39383694,0,148,4937623,0⟩,109,0⟩,
  ⟨[.swap],⟨0,0,0,0,1006,0⟩,0,0⟩,
  ⟨[],⟨910389,13719450,0,36,0,0⟩,143,0⟩]

def line163 : List Entry := [
  ⟨[.tri],⟨11782858,-2509007,4993088,67,0,4017501⟩,118,0⟩,
  ⟨[.tri,.tri],⟨8163320,11262324,0,69,209,0⟩,102,0⟩,
  ⟨[.four,.tri,.tri],⟨-22766394,27368985,0,76,1986275,0⟩,922027,0⟩,
  ⟨[.swap],⟨0,0,0,0,213,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,2443120,0⟩,0,0⟩,
  ⟨[],⟨5932645,19481026,0,31,0,0⟩,607,0⟩]

def line164 : List Entry := [
  ⟨[.tri],⟨10102514,-12656110,6597401,28,0,931304⟩,44,0⟩,
  ⟨[.tri,.tri],⟨1195005,9262221,0,44,73,0⟩,54,0⟩,
  ⟨[.four,.tri,.swap],⟨-7959028,17779413,0,45,177384,0⟩,70,0⟩,
  ⟨[.swap],⟨0,0,0,0,59,0⟩,0,0⟩,
  ⟨[],⟨12045884,16566030,0,31,0,0⟩,67,0⟩]

def line165 : List Entry := [
  ⟨[.tri],⟨189,-5677138,4779143,19,0,259⟩,256,0⟩,
  ⟨[.tri,.tri],⟨10066258,-18941563,0,18,200,0⟩,316,0⟩,
  ⟨[.swap],⟨0,0,0,0,244,0⟩,0,0⟩,
  ⟨[],⟨19209783,-10810121,0,19,0,0⟩,716,0⟩,
  ⟨[.four,.tri,.swap],⟨-17331162,27090784,0,865,0,0⟩,223,0⟩]

def line166 : List Entry := [
  ⟨[.tri],⟨10936662,591699,10388897,459,0,11429285⟩,609,0⟩,
  ⟨[.tri,.tri],⟨-19398204,5471092,0,5590010,960,0⟩,488,0⟩,
  ⟨[.swap],⟨0,0,0,0,526,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,4553344,0⟩,0,0⟩,
  ⟨[],⟨27948074,3429759,0,170,0,0⟩,275412,0⟩,
  ⟨[.four,.tri,.swap],⟨-13409743,5350411,0,329,0,0⟩,891,0⟩]

def line167 : List Entry := [
  ⟨[.tri],⟨45,12541915,4700815,1939347,0,137⟩,116,0⟩,
  ⟨[.tri,.tri],⟨-15298771,1113807,0,79,106,0⟩,154,0⟩,
  ⟨[.four,.tri,.swap],⟨1309350,8814989,0,97,7573,0⟩,154,0⟩,
  ⟨[.swap],⟨0,0,0,0,695,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,8033069,0⟩,0,0⟩,
  ⟨[],⟨16438447,5254695,0,68,0,0⟩,276,0⟩]

def line168 : List Entry := [
  ⟨[.tri],⟨55,12088135,8393758,6603473,0,150⟩,411,0⟩,
  ⟨[.tri,.tri],⟨-871343,-1075243,0,176,145,0⟩,149,0⟩,
  ⟨[.swap],⟨0,0,0,0,325,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,3006634,0⟩,0,0⟩,
  ⟨[],⟨22246962,-13537439,0,144,0,0⟩,321,0⟩,
  ⟨[.four,.tri,.swap],⟨-9154599,15542681,0,2207234,0,0⟩,28127,0⟩]

def line169 : List Entry := [
  ⟨[.tri],⟨251,-7837228,11880691,116,0,9346⟩,318,0⟩,
  ⟨[.four,.swap],⟨-8077658,6468514,0,102,0,15337566⟩,318,0⟩,
  ⟨[.swap],⟨0,0,0,0,9171,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,9121,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,2221319,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,2492096,0⟩,0,0⟩,
  ⟨[],⟨27405895,5947655,0,196,0,0⟩,288,0⟩,
  ⟨[.four,.tri,.swap],⟨-9707048,18480890,0,390,0,0⟩,288,0⟩]

def line170 : List Entry := [
  ⟨[.tri],⟨14172744,6570405,3014819,24,0,21950886⟩,25,0⟩,
  ⟨[.tri,.tri],⟨-10427738,4902937,0,43,260,0⟩,24,0⟩,
  ⟨[.tri,.four,.tri],⟨427257,10178766,0,13,10501812,0⟩,43,0⟩,
  ⟨[.swap],⟨0,0,0,0,1420705,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-30509062,-493363,0,41,0,0⟩,23,0⟩]

def line171 : List Entry := [
  ⟨[.tri,.four],⟨-23134285,8503358,7021635,84,265,490⟩,137,0⟩,
  ⟨[.tri],⟨19824499,14546517,0,8329052,0,7931244⟩,222,0⟩,
  ⟨[.tri,.four,.tri],⟨41112293,-2892492,0,120,4877006,0⟩,2598,0⟩,
  ⟨[.swap],⟨0,0,0,0,4406,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,145,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-38479904,-9516169,0,1338,0,0⟩,156,0⟩]

def line172 : List Entry := [
  ⟨[.tri,.swap,.four],⟨40,29243244,10289066,466187,2648,20241425⟩,10785932,0⟩,
  ⟨[.tri,.swap],⟨-9510188,1634537,0,330,0,352863⟩,121,0⟩,
  ⟨[.tri,.four,.tri],⟨6436439,1721741,0,102,3723409,0⟩,2638,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,2651,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,571,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-6619657,-13469427,0,510,0,0⟩,202,0⟩]

def line173 : List Entry := [
  ⟨[.tri],⟨1573,6592712,9098815,40,0,1049⟩,268,8830977⟩,
  ⟨[.tri,.four],⟨10584676,5759513,0,28,81,111⟩,102,0⟩,
  ⟨[.tri,.swap,.four],⟨0,0,0,0,1673,11246996⟩,0,0⟩,
  ⟨[.four],⟨0,0,0,0,0,7709012⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨23018525,1296515,0,386,28,0⟩,27,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,85,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,1417571,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-42177215,1109421,0,3247995,0,0⟩,26,0⟩]

def line174 : List Entry := [
  ⟨[.four,.swap,.tri],⟨8,-4472989,4937847,7,11,23⟩,9,14568808⟩,
  ⟨[.four,.four,.swap],⟨-5401363,27833904,0,15,16,65⟩,9,0⟩,
  ⟨[.tri],⟨0,0,0,0,18,72⟩,0,0⟩,
  ⟨[.tri,.tri],⟨-3673194,-2177800,0,11,17,0⟩,9,0⟩,
  ⟨[.four,.swap,.four],⟨0,0,0,0,0,81⟩,0,0⟩,
  ⟨[.swap],⟨0,0,0,0,73,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,35,0⟩,0,0⟩,
  ⟨[],⟨6849879,-6203849,0,6,0,0⟩,18,0⟩]

def line175 : List Entry := [
  ⟨[.four,.swap,.tri],⟨165,15103780,11364535,5860786,765,0⟩,788,1181897⟩,
  ⟨[.four,.tri,.four],⟨98197816,100000000,0,606,0,28275⟩,446,0⟩,
  ⟨[.four,.four],⟨-100000000,-84952765,0,0,0,2627⟩,0,0⟩,
  ⟨[.swap],⟨0,0,0,0,2371980,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,2879,0⟩,0,0⟩,
  ⟨[],⟨14253929,3620242,0,162,0,0⟩,8559936,0⟩]

def line176 : List Entry := [
  ⟨[.tri],⟨83,-36638807,2463766,5,10,11280911⟩,8,0⟩,
  ⟨[.four,.tri,.tri],⟨-6566871,35456426,0,5,36,22060518⟩,8,0⟩,
  ⟨[.tri,.tri],⟨-22605433,40513926,0,6,31,0⟩,6,0⟩,
  ⟨[.swap],⟨0,0,0,0,1620609,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨0,0,0,0,84,0⟩,0,0⟩,
  ⟨[],⟨369394,-12161653,0,3,0,0⟩,10,0⟩]

def line177 : List Entry := [
  ⟨[.tri],⟨102,5838395,5079129,5,40,27154151⟩,12,0⟩,
  ⟨[.tri,.tri],⟨14300857,-6637025,0,18,14,0⟩,9,0⟩,
  ⟨[.four,.tri,.tri],⟨-32794711,36829702,0,18,985,0⟩,10,0⟩,
  ⟨[.swap],⟨0,0,0,0,322,0⟩,0,0⟩,
  ⟨[],⟨4035991,545529,0,8,0,0⟩,13,0⟩]

def line178 : List Entry := [
  ⟨[.tri],⟨107,-24412142,8677895,70,848,1880⟩,773,0⟩,
  ⟨[.four,.tri,.tri],⟨-2793055,26359866,0,56,0,759079⟩,105,0⟩,
  ⟨[.tri,.tri],⟨6734407,1271683,0,156,3374,0⟩,166,0⟩,
  ⟨[.swap],⟨0,0,0,0,3455,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨0,0,0,0,174,0⟩,0,0⟩,
  ⟨[],⟨13508889,146707,0,48,0,0⟩,3474370,0⟩]

def line179 : List Entry := [
  ⟨[.tri],⟨19,-12235308,3137622,113,15,28⟩,16,0⟩,
  ⟨[.tri,.tri],⟨-3907907,-13572935,0,702917,35,0⟩,15,0⟩,
  ⟨[.swap],⟨0,0,0,0,24,0⟩,0,0⟩,
  ⟨[],⟨12010482,-2678221,0,27,0,0⟩,40,0⟩,
  ⟨[.four,.tri,.swap],⟨-715729,5378661,0,32,0,0⟩,17,0⟩]

def line180 : List Entry := [
  ⟨[.tri],⟨90,-14212485,6275498,150,13741899,7783978⟩,2992554,0⟩,
  ⟨[.tri,.tri],⟨-5744861,16214052,0,107,1072,0⟩,105,0⟩,
  ⟨[.swap],⟨0,0,0,0,232,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,9775,0⟩,0,0⟩,
  ⟨[],⟨15947723,-8168383,0,47,0,0⟩,629778,0⟩,
  ⟨[.four,.tri,.swap],⟨-27232483,9637699,0,104,0,0⟩,7558667,0⟩]

def line181 : List Entry := [
  ⟨[.tri],⟨7,-24276936,1730706,24,294,180⟩,47,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,57,9280866⟩,0,0⟩,
  ⟨[.tri,.tri],⟨-451923,-7089033,0,67,32,0⟩,24,0⟩,
  ⟨[.four,.tri,.swap],⟨-11486117,23816527,0,30,73,0⟩,32,0⟩,
  ⟨[.swap],⟨0,0,0,0,102,0⟩,0,0⟩,
  ⟨[],⟨6982984,-9570770,0,19,0,0⟩,28,0⟩]

def line182 : List Entry := [
  ⟨[.tri],⟨102,9786622,12037157,8240548,1339,1302⟩,3245,0⟩,
  ⟨[.tri,.tri],⟨1863707,-775213,0,760,1931681,0⟩,762,0⟩,
  ⟨[.swap],⟨0,0,0,0,1702,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,2126048,0⟩,0,0⟩,
  ⟨[],⟨8832853,-3974554,0,1996401,0,0⟩,907,0⟩,
  ⟨[.four,.tri,.swap],⟨-844869,6568,0,14644762,0,0⟩,645,0⟩]

def line183 : List Entry := [
  ⟨[.tri],⟨27,-2159107,4332122,261,86,5786325⟩,31,0⟩,
  ⟨[.four,.swap],⟨-10317506,9182048,0,2108,0,7570930⟩,57,0⟩,
  ⟨[.swap],⟨0,0,0,0,720,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,283,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,163,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,8544373,0⟩,0,0⟩,
  ⟨[],⟨5515127,-5751365,0,20,0,0⟩,89,0⟩,
  ⟨[.four,.tri,.swap],⟨-6272051,5871557,0,32,0,0⟩,92,0⟩]

def line184 : List Entry := [
  ⟨[.tri],⟨2532214,12218864,2102661,11,15,10433218⟩,13,0⟩,
  ⟨[.tri,.tri],⟨8081614,10583870,0,25,48,0⟩,9,0⟩,
  ⟨[.tri,.four,.tri],⟨152345,8386964,0,8,85629,0⟩,22,0⟩,
  ⟨[.swap],⟨0,0,0,0,9716067,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-25744583,-846313,0,11,0,0⟩,9,0⟩]

def line185 : List Entry := [
  ⟨[.tri],⟨19,8934815,1770878,5,59,20081553⟩,8,0⟩,
  ⟨[.tri,.four],⟨-21032397,18321620,0,6,9,81⟩,8,0⟩,
  ⟨[.tri,.four,.tri],⟨28258986,-8497427,0,4,31,0⟩,7,0⟩,
  ⟨[.swap],⟨0,0,0,0,152,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,83,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-22881421,-4603487,0,6,0,0⟩,6,0⟩]

def line186 : List Entry := [
  ⟨[.tri],⟨18,5500349,8103824,3507011,193,3534164⟩,243,0⟩,
  ⟨[.tri,.swap,.four],⟨0,0,0,0,296,14823929⟩,0,0⟩,
  ⟨[.tri,.tri],⟨6245606,5887289,0,2062288,1206921,0⟩,135,0⟩,
  ⟨[.tri,.four,.tri],⟨126,10099085,0,120,979960,0⟩,295,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,169,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-10153192,-1785501,0,730,0,0⟩,140,0⟩]

def line187 : List Entry := [
  ⟨[.tri],⟨7,-2230957,2543494,4,13,27⟩,11,17121573⟩,
  ⟨[.tri,.four],⟨1794729,12036620,0,6,16,42⟩,9,0⟩,
  ⟨[.tri,.swap,.four],⟨0,0,0,0,27,2022541⟩,0,0⟩,
  ⟨[.four],⟨0,0,0,0,0,2211616⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨3277675,2101728,0,5,29,0⟩,14,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,42,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,1446858,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-21516515,-6551691,0,8,0,0⟩,10,0⟩]

def line188 : List Entry := [
  ⟨[.four,.tri,.swap],⟨-12890318,19049909,1315123,10,8,153⟩,7,0⟩,
  ⟨[.swap],⟨56,-3673991,0,5,10254592,0⟩,11,0⟩,
  ⟨[.tri,.swap],⟨5922590,4908665,0,10,45,0⟩,6,0⟩,
  ⟨[.four,.tri,.tri],⟨0,0,0,0,123,0⟩,0,0⟩,
  ⟨[],⟨510,-2655120,0,5,0,0⟩,8,0⟩]

def line189 : List Entry := [
  ⟨[.four,.tri,.swap],⟨93001815,100000000,4732152,171,0,1308⟩,60,0⟩,
  ⟨[.swap],⟨10460233,-6994426,0,29,8366057,0⟩,93,0⟩,
  ⟨[.four,.tri,.tri],⟨0,0,0,0,100,0⟩,0,0⟩,
  ⟨[],⟨480,4633537,0,84,0,0⟩,77,0⟩,
  ⟨[.tri,.swap],⟨-100000000,-87502433,0,0,0,0⟩,0,0⟩]

def line190 : List Entry := [
  ⟨[.swap],⟨6660808,13910592,6867632,11,39,0⟩,29,0⟩,
  ⟨[.tri,.swap],⟨5554857,9812885,0,43,133,0⟩,23,0⟩,
  ⟨[.four,.tri,.swap],⟨-1822061,11326291,0,15,708087,0⟩,51,0⟩,
  ⟨[],⟨6067040,-21941808,0,9,0,0⟩,27,0⟩]

def line191 : List Entry := [
  ⟨[.swap],⟨28420201,-29253832,17542864,72,6646695,0⟩,259,0⟩,
  ⟨[.tri,.swap],⟨14532968,-13116897,0,56,73,0⟩,51,0⟩,
  ⟨[],⟨430,11761189,0,368474,0,0⟩,35,0⟩,
  ⟨[.four,.tri,.swap],⟨-5983301,20710623,0,120,0,0⟩,102,0⟩]

def line192 : List Entry := [
  ⟨[.swap],⟨26035065,-467843,19254795,83,16015986,0⟩,1194,0⟩,
  ⟨[.tri,.swap],⟨-18473955,15123418,0,277,3847487,0⟩,357,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,10824160,0⟩,0,0⟩,
  ⟨[],⟨13988084,3340204,0,54,0,0⟩,1200,0⟩,
  ⟨[.four,.tri,.swap],⟨-4103257,9252749,0,323,0,0⟩,248,0⟩]

def line193 : List Entry := [
  ⟨[.swap],⟨120,-9119667,2648335,19,2046384,0⟩,38,0⟩,
  ⟨[.tri,.swap],⟨-32273595,16590626,0,41,176,0⟩,26,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,470,0⟩,0,0⟩,
  ⟨[],⟨24903953,726923,0,13,0,0⟩,25,0⟩,
  ⟨[.four,.tri,.swap],⟨11943164,334075,0,19,0,0⟩,26,0⟩]

def line194 : List Entry := [
  ⟨[.four,.swap],⟨-12440764,22818709,17854783,229,986,7625504⟩,1089,0⟩,
  ⟨[.swap],⟨7623010,-27956079,0,861,1991,0⟩,3869,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,303527,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,13666761,0⟩,0,0⟩,
  ⟨[],⟨20564488,-4719140,0,355,0,0⟩,267,0⟩,
  ⟨[.four,.tri,.swap],⟨6296157,13831896,0,1521749,0,0⟩,173,0⟩]

def line195 : List Entry := [
  ⟨[.swap],⟨317,2920620,1964617,3,1010,0⟩,5,0⟩,
  ⟨[.tri,.swap],⟨-10504142,-8115679,0,3,37,0⟩,4,0⟩,
  ⟨[.tri,.four,.tri],⟨22,-12541727,0,3,59,0⟩,5,0⟩,
  ⟨[.four,.tri,.swap],⟨15414181,3807515,0,3,33,0⟩,4,0⟩]

def line196 : List Entry := [
  ⟨[.swap],⟨6740455,-9603296,17422251,71,12018283,0⟩,59,0⟩,
  ⟨[.tri,.swap],⟨11604007,-2759526,0,1820590,168516,0⟩,26,0⟩,
  ⟨[.tri,.four,.tri],⟨549280,16497235,0,20,55,0⟩,30,0⟩,
  ⟨[.four,.tri,.swap],⟨11291326,6635440,0,193,0,0⟩,38,0⟩]

def line197 : List Entry := [
  ⟨[.swap,.four],⟨165,11830746,18356363,72,0,9671277⟩,273,0⟩,
  ⟨[.swap],⟨26580202,3099557,0,75,8506903,0⟩,622,0⟩,
  ⟨[.tri,.swap],⟨-10740244,16366877,0,115,1065,0⟩,249,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,799,0⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,1901981,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨9966785,9600392,0,134,0,0⟩,642,0⟩]

def line198 : List Entry := [
  ⟨[.tri,.swap,.four],⟨46,-2881329,3370212,6,3018629,24219245⟩,28,0⟩,
  ⟨[.tri,.swap],⟨-23774126,2432426,0,17,4764580,0⟩,9,0⟩,
  ⟨[.tri,.four,.tri],⟨175,5987075,0,14,10,0⟩,10,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,285,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨196593,-5360333,0,22,0,0⟩,9,0⟩]

def line199 : List Entry := [
  ⟨[.swap],⟨17946252,-18832593,14154709,33,109,0⟩,119,15097220⟩,
  ⟨[.four,.swap],⟨12202634,15131034,0,46,68,7813802⟩,67,0⟩,
  ⟨[.swap,.four],⟨2774130,7485806,0,44,0,4851468⟩,130,0⟩,
  ⟨[.tri,.swap,.four],⟨0,0,0,0,0,13673751⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,522,0⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,890,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,9187965,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-48162723,32960279,0,91,0,0⟩,267,0⟩]

def line200 : List Entry := [
  ⟨[.swap],⟨5811960,-5250081,7013667,8,52,0⟩,27,0⟩,
  ⟨[.four,.tri,.swap],⟨-27599860,8959404,0,57,31,0⟩,22,0⟩,
  ⟨[],⟨8811468,-14737728,0,8,0,0⟩,19,0⟩,
  ⟨[.tri,.swap],⟨30510369,-5154669,0,29,0,0⟩,17,0⟩]

def line201 : List Entry := [
  ⟨[.swap],⟨3448865,2783849,4422486,38,82,0⟩,82,0⟩,
  ⟨[],⟨5371474,2895060,0,27,0,0⟩,68,0⟩,
  ⟨[.four,.tri,.swap],⟨100000000,100000000,0,99,0,0⟩,129,0⟩,
  ⟨[.tri,.swap],⟨-97764564,-97463158,0,0,0,0⟩,0,0⟩]

def line202 : List Entry := [
  ⟨[.swap],⟨31,-2366387,7429269,3548778,412161,0⟩,2360173,0⟩,
  ⟨[.four,.tri,.swap],⟨-11409909,14533191,0,261,2042455,0⟩,208,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,1939221,0⟩,0,0⟩,
  ⟨[],⟨20653974,-5849975,0,79,0,0⟩,242,0⟩,
  ⟨[.tri,.swap],⟨-1638473,6453971,0,116,0,0⟩,1906132,0⟩]

def line203 : List Entry := [
  ⟨[.swap],⟨637,-2919586,6382253,3523137,176,0⟩,155,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,190,0⟩,0,0⟩,
  ⟨[],⟨17630763,2880211,0,36,0,0⟩,112,0⟩,
  ⟨[.tri,.swap],⟨-10465937,2476546,0,83,0,0⟩,89,0⟩,
  ⟨[.four,.tri,.swap],⟨6499086,6271924,0,97,0,0⟩,210,0⟩]

def line204 : List Entry := [
  ⟨[.four],⟨120,-8752804,15100633,1164,0,180⟩,1373,0⟩,
  ⟨[.four,.tri],⟨-9275538,9439900,0,165,141,0⟩,129,0⟩,
  ⟨[.swap],⟨0,0,0,0,1714583,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,250,0⟩,0,0⟩,
  ⟨[],⟨25128483,-14182231,0,2328,0,0⟩,274,0⟩,
  ⟨[.four,.tri,.swap],⟨20178967,3190972,0,260,0,0⟩,194,0⟩]

def line205 : List Entry := [
  ⟨[.swap],⟨14996762,-2344011,3415957,15,2333829,0⟩,44,0⟩,
  ⟨[.tri,.four,.tri],⟨903643,-2858780,0,275,11216104,0⟩,36,0⟩,
  ⟨[.four,.tri,.swap],⟨-22348901,19212162,0,13,28,0⟩,16,0⟩,
  ⟨[.tri,.swap],⟨1438083,-8705603,0,56,0,0⟩,21,0⟩]

def line206 : List Entry := [
  ⟨[.swap],⟨1449227,8989519,3890356,41,4435217,0⟩,106,0⟩,
  ⟨[.tri,.four,.tri],⟨14866180,-1710589,0,72,1295,0⟩,153,0⟩,
  ⟨[.tri,.swap],⟨-9992660,-4064097,0,35,0,0⟩,49,0⟩,
  ⟨[.four,.tri,.swap],⟨-3830065,3853762,0,4301963,0,0⟩,35,0⟩]

def line207 : List Entry := [
  ⟨[.swap,.four],⟨9673571,5584616,11395797,381,0,1043626⟩,789,0⟩,
  ⟨[.swap],⟨14258133,-4086889,0,32349,1718455,0⟩,563,0⟩,
  ⟨[.four,.tri],⟨-8413810,5441278,0,109,135,0⟩,91,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,1504,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨10184980,-1442107,0,140,0,0⟩,99,0⟩]

def line208 : List Entry := [
  ⟨[.tri,.swap,.four],⟨13,-7003936,5333381,7,16,11676043⟩,13,0⟩,
  ⟨[.tri,.four,.tri],⟨4379595,-23517940,0,6,18,0⟩,8,0⟩,
  ⟨[.four,.tri,.swap],⟨-20400674,31812686,0,7,37,0⟩,6,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,15115410,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨2562947,1518941,0,5,0,0⟩,7,0⟩]

def line209 : List Entry := [
  ⟨[.tri,.swap,.four],⟨51,-10350339,12082141,31,146,6827953⟩,53,0⟩,
  ⟨[.tri,.four,.tri],⟨2070978,-5226013,0,24,40,0⟩,31,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,82,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨13598142,-321285,0,32,0,0⟩,19,0⟩,
  ⟨[.four,.tri,.swap],⟨-1073493,8760713,0,13509651,0,0⟩,31,0⟩]

def line210 : List Entry := [
  ⟨[.swap],⟨1952518,-1106940,24534337,9010998,1272706,0⟩,14594178,5293067⟩,
  ⟨[.swap,.four],⟨7876961,12553948,0,3061,0,5928072⟩,3007122,0⟩,
  ⟨[.four,.swap],⟨3629682,9249259,0,1727,0,1376⟩,245,0⟩,
  ⟨[.tri,.swap,.four],⟨0,0,0,0,0,4474⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,873,0⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,4158,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,2706,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨11907131,8065684,0,546,0,0⟩,162,0⟩]

def line211 : List Entry := [
  ⟨[.four,.swap,.tri],⟨16,-9179841,4579600,4807474,691,9430264⟩,91,0⟩,
  ⟨[.four,.tri,.swap],⟨-17278083,10688947,0,54,839402,0⟩,253,0⟩,
  ⟨[.swap],⟨0,0,0,0,607626,0⟩,0,0⟩,
  ⟨[.tri],⟨0,0,0,0,96,0⟩,0,0⟩,
  ⟨[],⟨17627289,-8782963,0,23,0,0⟩,202,0⟩,
  ⟨[.tri,.swap],⟨-2903920,3075706,0,117,0,0⟩,114,0⟩]

def line212 : List Entry := [
  ⟨[.swap],⟨44,13321159,5323002,9061814,171,0⟩,245,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,545,0⟩,0,0⟩,
  ⟨[],⟨13963692,-4291885,0,194,0,0⟩,163,0⟩,
  ⟨[.four,.tri,.swap],⟨93449962,100000000,0,3002,0,0⟩,579,0⟩,
  ⟨[.tri,.swap],⟨-100000000,-92700873,0,0,0,0⟩,0,0⟩]

def line213 : List Entry := [
  ⟨[.four,.swap,.tri],⟨3639983,-16258814,7242191,512,0,2122⟩,1025,0⟩,
  ⟨[.tri,.four,.tri],⟨13583521,-6866922,0,1263,4920,0⟩,2112148,0⟩,
  ⟨[.four,.tri,.swap],⟨630066,7902137,0,393,2109,0⟩,700,0⟩,
  ⟨[.swap],⟨0,0,0,0,4193490,0⟩,0,0⟩,
  ⟨[.tri],⟨0,0,0,0,3791,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨-6073432,2829016,0,336,0,0⟩,3747,0⟩]

def line214 : List Entry := [
  ⟨[.swap],⟨84,6085610,5464175,7979270,156,0⟩,9776825,0⟩,
  ⟨[.tri,.four,.tri],⟨15518313,1974868,0,830,204,0⟩,195,0⟩,
  ⟨[.tri],⟨0,0,0,0,1847,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨-12304969,9736694,0,295,0,0⟩,6503373,0⟩,
  ⟨[.four,.tri,.swap],⟨-11023566,2337700,0,1025,0,0⟩,152,0⟩]

def line215 : List Entry := [
  ⟨[.swap,.four],⟨23215309,-1821889,5131225,23,0,701⟩,36,0⟩,
  ⟨[.swap],⟨112,-118876,0,8748130,537,0⟩,52,0⟩,
  ⟨[.four,.tri],⟨-179491,8083250,0,22,91,0⟩,24,0⟩,
  ⟨[.tri],⟨0,0,0,0,76,0⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,401,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-15896131,2079558,0,39,0,0⟩,18,0⟩]

def line216 : List Entry := [
  ⟨[.tri,.swap,.four],⟨7,-7634442,1993321,21,62,18398611⟩,48,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,86,2305110⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨973677,-5950283,0,44,444,0⟩,46,0⟩,
  ⟨[.four,.tri,.swap],⟨-18120120,20121479,0,54,93,0⟩,46,0⟩,
  ⟨[.tri],⟨0,0,0,0,124,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨1424932,-1770128,0,52,0,0⟩,35,0⟩]

def line217 : List Entry := [
  ⟨[.tri,.swap,.four],⟨35,8137752,13726090,13494631,513,5145808⟩,1569403,0⟩,
  ⟨[.tri,.four,.tri],⟨8390473,-4552596,0,249,1199,0⟩,358,0⟩,
  ⟨[.tri],⟨0,0,0,0,226,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,455,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨6185390,-2065836,0,4533291,0,0⟩,190,0⟩,
  ⟨[.four,.tri,.swap],⟨-5056239,4356098,0,9782835,0,0⟩,328,0⟩]

def line218 : List Entry := [
  ⟨[.swap],⟨1158651,-13839991,11729966,2564749,2260162,0⟩,404383,26344⟩,
  ⟨[.four],⟨0,0,0,0,2455450,2437⟩,0,0⟩,
  ⟨[.swap,.four],⟨13116359,7602064,0,1174,0,9757738⟩,1771,0⟩,
  ⟨[.four,.tri],⟨974725,10301365,0,1039,2605,0⟩,1774,0⟩,
  ⟨[.tri,.swap,.four],⟨0,0,0,0,0,24529⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,1262359,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,2009,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-3795567,1519600,0,1059,0,0⟩,534,0⟩]

def line219 : List Entry := [
  ⟨[.tri,.four,.tri],⟨38,7590386,3845159,5,235,2118638⟩,12,0⟩,
  ⟨[.swap],⟨13133373,2207314,0,5,3719335,0⟩,9,0⟩,
  ⟨[.four,.tri,.swap],⟨-14826667,13305821,0,13,11,0⟩,10,0⟩,
  ⟨[.swap,.tri],⟨0,0,0,0,93,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨5467783,-7760079,0,12,0,0⟩,8,0⟩]

def line220 : List Entry := [
  ⟨[.swap],⟨8648379,-2887645,3412574,6128291,1837069,0⟩,429,0⟩,
  ⟨[.tri,.four,.tri],⟨952,8868081,0,276,774,0⟩,570,0⟩,
  ⟨[.four,.tri,.swap],⟨94059326,100000000,0,323,0,0⟩,296,0⟩,
  ⟨[.tri,.swap],⟨-100000000,-96693540,0,0,0,0⟩,0,0⟩]

def line221 : List Entry := [
  ⟨[.tri,.swap,.four],⟨18,-6189403,3572731,6,39,14939544⟩,12,0⟩,
  ⟨[.tri,.four,.tri],⟨17,6999981,0,4,12,143⟩,10,0⟩,
  ⟨[.four,.tri,.swap],⟨-8825952,18086870,0,8,26,0⟩,9,0⟩,
  ⟨[.swap,.tri],⟨0,0,0,0,1926502,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,297,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨891124,826698,0,7,0,0⟩,14,0⟩]

def line222 : List Entry := [
  ⟨[.tri,.swap,.four],⟨5281,-3499324,14265925,8068962,89277,2811595⟩,91528,0⟩,
  ⟨[.swap,.tri],⟨651,14014171,0,963,1010,0⟩,10843010,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,2095632,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,6193930,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨8158820,3674075,0,705,0,0⟩,1016,0⟩,
  ⟨[.four,.tri,.swap],⟨-8253568,18755088,0,2078,0,0⟩,8379835,0⟩]

def line223 : List Entry := [
  ⟨[.swap],⟨1940243,-20527844,8261417,50,101,0⟩,114,441⟩,
  ⟨[.swap,.four],⟨10238549,3884582,0,33,77,155⟩,85,0⟩,
  ⟨[.four,.swap],⟨2484452,13039721,0,54,0,262⟩,87,0⟩,
  ⟨[.tri,.swap,.four],⟨0,0,0,0,0,270⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,118,0⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,125,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,283,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨5987710,-4015250,0,82,0,0⟩,367,0⟩]

def line224 : List Entry := [
  ⟨[.tri,.swap,.four],⟨1,-21800052,2932759,15,10,60461⟩,4,9680098⟩,
  ⟨[.tri,.four,.tri],⟨3,5506965,0,10,14,14⟩,6,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,42,42⟩,0,0⟩,
  ⟨[],⟨0,0,0,0,0,44⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-2023455,11597591,0,22,7,0⟩,7,0⟩,
  ⟨[.tri],⟨0,0,0,0,16,0⟩,0,0⟩,
  ⟨[.swap,.tri],⟨0,0,0,0,11,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨-385472,-1399675,0,14,0,0⟩,5,0⟩]

def line225 : List Entry := [
  ⟨[.tri,.swap,.four],⟨125,-5659077,6155981,1184043,16203,4161458⟩,1529,0⟩,
  ⟨[.tri,.four,.tri],⟨165,3112242,0,2669579,1099798,0⟩,4488686,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,391,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨100000000,100000000,0,4356290,0,0⟩,410,0⟩,
  ⟨[.tri,.swap],⟨-99715097,-94945136,0,0,0,0⟩,0,0⟩]

def line226 : List Entry := [
  ⟨[.four,.tri,.swap],⟨-13491357,2357547,8846775,1709653,71,10611536⟩,46,0⟩,
  ⟨[.tri,.swap],⟨-15825838,19669799,0,11450229,11300734,0⟩,63,0⟩,
  ⟨[.four,.tri,.tri],⟨0,0,0,0,2772653,0⟩,0,0⟩,
  ⟨[.swap],⟨15603818,91783583,0,29,0,0⟩,2591289,0⟩,
  ⟨[],⟨0,-100000000,0,0,0,0⟩,0,0⟩]

def line227 : List Entry := [
  ⟨[.four,.tri,.swap],⟨88141844,100000000,10911000,4293,0,2868013⟩,2109,0⟩,
  ⟨[.four,.tri,.tri],⟨0,0,0,0,6880819,0⟩,0,0⟩,
  ⟨[.swap],⟨21950836,100000000,0,1082,0,0⟩,7431065,0⟩,
  ⟨[.tri,.swap],⟨-100000000,-92883585,0,0,0,0⟩,0,0⟩,
  ⟨[],⟨0,-97023169,0,0,0,0⟩,0,0⟩]

def line228 : List Entry := [
  ⟨[.four,.four,.swap],⟨-8799717,-4558249,4980851,61,254,2066256⟩,474,0⟩,
  ⟨[.tri,.swap],⟨-26958172,36381406,0,147,10982096,0⟩,65,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,366,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,304298,0⟩,0,0⟩,
  ⟨[],⟨2895,-5274239,0,59,0,0⟩,3708948,0⟩,
  ⟨[.swap],⟨31143979,-8101726,0,33,0,0⟩,226,0⟩]

def line229 : List Entry := [
  ⟨[.four,.four],⟨-16231588,28739452,21150256,5952470,0,8901812⟩,916,0⟩,
  ⟨[.four,.four,.tri],⟨-18454747,-1619213,0,1240,45352,0⟩,3327,0⟩,
  ⟨[.tri,.swap],⟨0,0,0,0,4851159,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,1588,0⟩,0,0⟩,
  ⟨[],⟨12432700,9703785,0,601,0,0⟩,4536188,0⟩,
  ⟨[.swap],⟨45310026,-5924426,0,1479,0,0⟩,7608462,0⟩]

def line230 : List Entry := [
  ⟨[.four,.four],⟨-38147319,15572776,22971589,7256388,1871280,8394135⟩,2892,0⟩,
  ⟨[.four,.four,.tri],⟨-21771096,11982541,0,16867,9219396,0⟩,10208492,0⟩,
  ⟨[.tri,.swap],⟨0,0,0,0,16555378,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,1662598,0⟩,0,0⟩,
  ⟨[],⟨13133133,-4949693,0,1867,0,0⟩,8207238,0⟩,
  ⟨[.swap],⟨36571535,-1869752,0,1981,0,0⟩,6792649,0⟩]

def line231 : List Entry := [
  ⟨[.four,.four],⟨-11136273,25015131,29253704,701,0,6362249⟩,137,0⟩,
  ⟨[.four,.swap,.tri],⟨46453100,7314837,0,131,1899230,0⟩,239,0⟩,
  ⟨[.four,.four,.tri],⟨7391014,-506009,0,151,184,0⟩,360,0⟩,
  ⟨[.tri,.swap],⟨0,0,0,0,14523911,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,476,0⟩,0,0⟩,
  ⟨[],⟨7638778,18769384,0,91,0,0⟩,225,0⟩]

def line232 : List Entry := [
  ⟨[.four,.swap],⟨13226872,15980424,5065494,37,95,14154685⟩,39,0⟩,
  ⟨[.four,.four],⟨0,0,0,0,97,716657⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨1822102,2512809,0,45,155,0⟩,77,0⟩,
  ⟨[.four,.four,.tri],⟨-20209671,9292131,0,40,116,0⟩,74,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,182,0⟩,0,0⟩,
  ⟨[],⟨2952091,4050674,0,28,0,0⟩,87,0⟩]

def line233 : List Entry := [
  ⟨[.tri,.swap],⟨3517974,-3425212,1080258,23,113,0⟩,16,0⟩,
  ⟨[.four,.tri,.swap],⟨-10884782,-6075993,0,17,121,0⟩,25,0⟩,
  ⟨[.swap],⟨10067121,95521316,0,10,0,0⟩,32,0⟩,
  ⟨[],⟨0,-100000000,0,0,0,0⟩,0,0⟩]

def line234 : List Entry := [
  ⟨[.tri,.swap],⟨5254151,1992296,2699168,1522058,650,0⟩,209,0⟩,
  ⟨[.swap],⟨11093988,100000000,0,236,0,0⟩,367,0⟩,
  ⟨[.four,.tri,.swap],⟨-10591096,-6095542,0,120,0,0⟩,150,0⟩,
  ⟨[],⟨0,-97536728,0,0,0,0⟩,0,0⟩]

def line235 : List Entry := [
  ⟨[.tri,.swap],⟨-8564676,-13267509,3023367,2789,10880807,0⟩,3195,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,1994102,0⟩,0,0⟩,
  ⟨[.swap],⟨20216162,95128826,0,2863,0,0⟩,2318,0⟩,
  ⟨[.four,.tri,.swap],⟨-16979224,7608463,0,2838,0,0⟩,1983,0⟩,
  ⟨[],⟨0,-100000000,0,0,0,0⟩,0,0⟩]

def line236 : List Entry := [
  ⟨[.tri,.swap],⟨-8398659,24214610,14479804,2043749,1451445,0⟩,76,0⟩,
  ⟨[.four,.swap,.tri],⟨27684698,-5721714,0,50,6944734,0⟩,4751808,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,9584787,0⟩,0,0⟩,
  ⟨[],⟨14182374,11683371,0,78,0,0⟩,5701810,0⟩,
  ⟨[.four,.tri,.swap],⟨-28764727,13616430,0,2665091,0,0⟩,391,0⟩]

def line237 : List Entry := [
  ⟨[.four,.swap],⟨-6527196,370772,11354867,362,629,8722465⟩,75,0⟩,
  ⟨[.four,.swap,.tri],⟨873,-6621547,0,58,6918717,0⟩,869,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,5520113,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,5459619,0⟩,0,0⟩,
  ⟨[],⟨20904569,-14282645,0,28,0,0⟩,478,0⟩,
  ⟨[.four,.tri,.swap],⟨-12614627,23529055,0,73,0,0⟩,279,0⟩]

def line238 : List Entry := [
  ⟨[.tri,.swap,.four],⟨15474623,90391996,14444068,46,0,3887903⟩,925,0⟩,
  ⟨[.tri,.swap],⟨-11280465,-6882239,0,6585791,15814045,0⟩,91,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,6630,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-911302,6938422,0,13595239,0,0⟩,54,0⟩,
  ⟨[],⟨0,-100000000,0,0,0,0⟩,0,0⟩]

def line239 : List Entry := [
  ⟨[.tri,.swap],⟨9253126,13911775,3974572,1523703,200,0⟩,144,5329723⟩,
  ⟨[.four],⟨2746215,100000000,0,91,0,7146667⟩,274,0⟩,
  ⟨[.tri,.tri,.four],⟨0,-96271970,0,0,0,2710246⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,822,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,2806495,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-21048029,6352885,0,98,0,0⟩,59,0⟩]

def line240 : List Entry := [
  ⟨[.four,.four,.swap],⟨-8737013,13236549,3174471,119,28,82⟩,24,0⟩,
  ⟨[.tri,.tri],⟨-15354133,19612733,0,194,57,0⟩,26,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,72,0⟩,0,0⟩,
  ⟨[],⟨186,-8620719,0,28,0,0⟩,46,0⟩,
  ⟨[.swap],⟨32025569,-3613396,0,17,0,0⟩,1008,0⟩]

def line241 : List Entry := [
  ⟨[.four,.four,.swap],⟨87935199,100000000,3679199,681,0,1320819⟩,1907,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,10441,0⟩,0,0⟩,
  ⟨[],⟨4208569,4015880,0,1230,0,0⟩,3983,0⟩,
  ⟨[.swap],⟨15713273,-6350472,0,801,0,0⟩,2607,0⟩,
  ⟨[.tri,.swap],⟨-100000000,-94162115,0,0,0,0⟩,0,0⟩]

def line242 : List Entry := [
  ⟨[.four,.four,.swap],⟨-19234458,10849580,3503533,8,43,103253⟩,9,0⟩,
  ⟨[.tri,.tri],⟨18116493,14721535,0,9,18,0⟩,14,0⟩,
  ⟨[.four,.swap,.tri],⟨141,750995,0,7,7913569,0⟩,16,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,52,0⟩,0,0⟩,
  ⟨[],⟨1859652,-15218369,0,6,0,0⟩,15,0⟩]

def line243 : List Entry := [
  ⟨[.four,.four],⟨16632617,3987720,9620912,65,0,926444⟩,689,0⟩,
  ⟨[.four,.swap,.tri],⟨5216938,3699428,0,107,383,0⟩,460,0⟩,
  ⟨[.four,.four,.tri],⟨-254251,-3048884,0,987,310,0⟩,94,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,252,0⟩,0,0⟩,
  ⟨[],⟨1526806,3814530,0,58,0,0⟩,817,0⟩]

def line244 : List Entry := [
  ⟨[.four,.four],⟨13039886,22375826,9685943,310,363,1173⟩,235,0⟩,
  ⟨[.four],⟨942209,6505121,0,372,0,1844927⟩,375,0⟩,
  ⟨[.four,.four,.tri],⟨-3382948,20884872,0,188,1718785,0⟩,215,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,185,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,279,0⟩,0,0⟩,
  ⟨[],⟨10048185,-4537074,0,292,0,0⟩,396,0⟩]

def line245 : List Entry := [
  ⟨[.tri,.tri],⟨-15177909,16127258,19344959,709,23841252,0⟩,6060,0⟩,
  ⟨[.four,.tri,.swap],⟨-25472288,2417631,0,590375,5347863,0⟩,2214,0⟩,
  ⟨[.four,.tri,.tri],⟨0,0,0,0,1252,0⟩,0,0⟩,
  ⟨[],⟨20805728,3074836,0,66787,0,0⟩,407237,0⟩,
  ⟨[.swap],⟨21375472,19809191,0,742,0,0⟩,16797990,0⟩]

def line246 : List Entry := [
  ⟨[.four,.tri,.tri],⟨100000000,100000000,2668072,1004,125,0⟩,29,0⟩,
  ⟨[.swap],⟨289,88109257,0,41,0,0⟩,165,0⟩,
  ⟨[.tri,.swap],⟨-93331099,-89799170,0,0,0,0⟩,0,0⟩,
  ⟨[],⟨0,-100000000,0,0,0,0⟩,0,0⟩]

def line247 : List Entry := [
  ⟨[.tri,.tri],⟨-1548900,4194749,4691097,103,149,0⟩,114,0⟩,
  ⟨[.four,.tri,.swap],⟨-10029428,3077069,0,65,80,0⟩,54,0⟩,
  ⟨[],⟨376,6038135,0,76,0,0⟩,70,0⟩,
  ⟨[.swap],⟨23304946,-12628733,0,102,0,0⟩,77,0⟩]

def line248 : List Entry := [
  ⟨[.tri,.tri],⟨11936173,-8073899,4370125,165,40,0⟩,39,0⟩,
  ⟨[],⟨11716613,-20497810,0,48,0,0⟩,29,0⟩,
  ⟨[.swap],⟨1239925,7851071,0,25,0,0⟩,1125,0⟩,
  ⟨[.four,.tri,.swap],⟨-13968853,12211345,0,24,0,0⟩,65,0⟩]

def line249 : List Entry := [
  ⟨[.tri,.tri],⟨-17482739,-7157486,7139341,78,1624621,0⟩,234,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,2462,0⟩,0,0⟩,
  ⟨[],⟨6622891,8508307,0,48,0,0⟩,617,0⟩,
  ⟨[.swap],⟨19281138,12011755,0,173,0,0⟩,6388949,0⟩,
  ⟨[.four,.tri,.swap],⟨1409686,2613665,0,55,0,0⟩,299,0⟩]

def line250 : List Entry := [
  ⟨[.tri,.tri],⟨-6531845,2020121,1323725,13,29,0⟩,17,0⟩,
  ⟨[.four,.swap,.tri],⟨17686073,7111618,0,11,1701236,0⟩,53,0⟩,
  ⟨[.four,.tri,.swap],⟨-15829304,549790,0,27,6281620,0⟩,19,0⟩,
  ⟨[],⟨1339,-5508280,0,8,0,0⟩,44,0⟩]

def line251 : List Entry := [
  ⟨[.tri,.tri],⟨20816151,8663473,7430036,17,24,0⟩,18,0⟩,
  ⟨[.four,.swap,.tri],⟨215,19603222,0,61,32,0⟩,27,0⟩,
  ⟨[],⟨228,-13444328,0,11,0,0⟩,34,0⟩,
  ⟨[.four,.tri,.swap],⟨-2241821,4779116,0,177,0,0⟩,17,0⟩]

def line252 : List Entry := [
  ⟨[.four],⟨11944666,1752163,20918833,1212,0,8654848⟩,3733,0⟩,
  ⟨[.tri,.tri],⟨-13220786,1542590,0,1103,1357780,0⟩,4937,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,4244,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,22266,0⟩,0,0⟩,
  ⟨[],⟨23804468,-1570221,0,5467,0,0⟩,7906288,0⟩,
  ⟨[.four,.tri,.swap],⟨10415104,25229724,0,5747,0,0⟩,1392078,0⟩]

def line253 : List Entry := [
  ⟨[.tri,.tri],⟨-15153682,21546444,17504879,166,7507725,0⟩,56,0⟩,
  ⟨[.tri,.four,.tri],⟨92,20302780,0,44,24597160,0⟩,137,0⟩,
  ⟨[.four,.tri,.tri],⟨19008409,-8668285,0,50,81,0⟩,26,0⟩,
  ⟨[.swap],⟨7801780,14842491,0,66,0,0⟩,218,0⟩]

def line254 : List Entry := [
  ⟨[.tri,.four],⟨489874,5670801,2417280,9,14,327⟩,11,0⟩,
  ⟨[.tri,.four,.tri],⟨7344592,-3891676,0,6,15051632,0⟩,13,0⟩,
  ⟨[.four,.tri,.tri],⟨-32078954,21496103,0,8,64,0⟩,7,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,15235404,0⟩,0,0⟩,
  ⟨[.swap],⟨190,2322660,0,5,0,0⟩,11,0⟩]

def line255 : List Entry := [
  ⟨[.tri,.tri],⟨-30093500,19574110,3135686,397,517,0⟩,160,0⟩,
  ⟨[.tri,.four,.tri],⟨3285444,-12316339,0,60,7078896,0⟩,190,0⟩,
  ⟨[.swap],⟨31358530,1630815,0,27,0,0⟩,2238041,0⟩,
  ⟨[.four,.tri,.swap],⟨-8738439,6646885,0,4167762,0,0⟩,43,0⟩]

def line256 : List Entry := [
  ⟨[.tri,.four],⟨-3142148,17367485,6690545,14,36,245⟩,29,0⟩,
  ⟨[.tri,.four,.tri],⟨1385,-23178351,0,15,35,0⟩,20,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,189,0⟩,0,0⟩,
  ⟨[.swap],⟨33151029,-4340221,0,8,0,0⟩,16,0⟩,
  ⟨[.four,.tri,.swap],⟨-13284532,7122047,0,33,0,0⟩,20,0⟩]

def line257 : List Entry := [
  ⟨[.tri,.swap,.four],⟨879459,12097016,14401415,32769,0,6964545⟩,26704,0⟩,
  ⟨[.tri,.tri],⟨-9385755,12295268,0,77130,1757046,0⟩,57000,0⟩,
  ⟨[.tri,.four,.tri],⟨860885,-6598886,0,30433,48981,0⟩,56899,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,59750,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨30513926,-13121521,0,6256015,0,0⟩,26570,0⟩]

def line258 : List Entry := [
  ⟨[.tri,.tri],⟨18407396,12625113,17452996,257582,2451,0⟩,8793,14975546⟩,
  ⟨[.four],⟨4092,16023587,0,2631,0,885828⟩,3121,0⟩,
  ⟨[.swap,.four],⟨17039506,-16262042,0,1520,0,5152⟩,3040,0⟩,
  ⟨[.tri,.swap,.four],⟨0,0,0,0,0,163463⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,3585303,0⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,8088997,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,4717335,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-24429838,25803838,0,3435,0,0⟩,1101,0⟩]

def line259 : List Entry := [
  ⟨[.four,.swap,.tri],⟨34,-9504566,4364057,6,1168416,7722773⟩,20,0⟩,
  ⟨[.four,.four,.swap],⟨3793521,27818778,0,14,7,74⟩,7,0⟩,
  ⟨[.tri,.tri],⟨-1775025,6853394,0,19,55,0⟩,6,0⟩,
  ⟨[.tri],⟨0,0,0,0,73,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,83,0⟩,0,0⟩,
  ⟨[],⟨52,-12486687,0,5,0,0⟩,19,0⟩]

def line260 : List Entry := [
  ⟨[.four,.four,.swap],⟨100000000,100000000,10213598,286,0,2151⟩,406,0⟩,
  ⟨[.four,.swap,.tri],⟨4161179,-456037,0,286,1254,0⟩,780,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,3198,0⟩,0,0⟩,
  ⟨[],⟨5774670,-1044549,0,380,0,0⟩,5211432,0⟩,
  ⟨[.tri,.swap],⟨-89621532,-97559750,0,0,0,0⟩,0,0⟩]

def line261 : List Entry := [
  ⟨[.four,.swap,.tri],⟨616,12149624,6604897,17,0,3813616⟩,57,0⟩,
  ⟨[.tri,.tri],⟨6062970,-1303709,0,66,63,0⟩,24,0⟩,
  ⟨[.four,.tri,.swap],⟨1525880,-1241197,0,17,105,0⟩,44,0⟩,
  ⟨[.tri],⟨0,0,0,0,5108512,0⟩,0,0⟩,
  ⟨[],⟨74,-2227102,0,13,0,0⟩,220,0⟩]

def line262 : List Entry := [
  ⟨[.tri],⟨7583826,-1181959,11663437,26,164,0⟩,126,0⟩,
  ⟨[.tri,.tri],⟨6953046,-8910713,0,95,505,0⟩,211,0⟩,
  ⟨[],⟨2890682,-2836911,0,101,0,0⟩,135,0⟩,
  ⟨[.four,.tri,.swap],⟨11116833,-1650610,0,942905,0,0⟩,59,0⟩]

def line263 : List Entry := [
  ⟨[.tri],⟨412,-2053536,2573081,20,17176241,0⟩,76,0⟩,
  ⟨[.tri,.tri],⟨-14932020,-2467253,0,62,144,0⟩,29,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,526,0⟩,0,0⟩,
  ⟨[],⟨5965156,-887110,0,17,0,0⟩,32,0⟩,
  ⟨[.four,.tri,.swap],⟨-1777997,3435913,0,25,0,0⟩,35,0⟩]

def line264 : List Entry := [
  ⟨[.four,.swap,.tri],⟨36,13372504,5351257,5,13,2482107⟩,9,0⟩,
  ⟨[.tri,.tri],⟨-8685710,-4609433,0,7,163,0⟩,14,0⟩,
  ⟨[.four,.tri,.swap],⟨2617401,7093424,0,7,63,0⟩,10,0⟩,
  ⟨[.tri],⟨0,0,0,0,16101873,0⟩,0,0⟩,
  ⟨[],⟨862145,-14355846,0,8,0,0⟩,7,0⟩]

def line265 : List Entry := [
  ⟨[.tri],⟨9545001,17762271,14571330,8486,5800093,0⟩,18441,0⟩,
  ⟨[.tri,.tri],⟨1001419,4789844,0,8506,14790,0⟩,15649,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,340167,0⟩,0,0⟩,
  ⟨[],⟨12919745,-7511339,0,8404,0,0⟩,14348,0⟩,
  ⟨[.four,.tri,.swap],⟨6729313,-7117796,0,8266,0,0⟩,15955,0⟩]

def line266 : List Entry := [
  ⟨[.four],⟨10365752,-102687,7001199,93,7676,6976306⟩,702,0⟩,
  ⟨[.tri,.tri],⟨-15235166,2302309,0,5085380,10533,0⟩,204,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,357189,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,309,0⟩,0,0⟩,
  ⟨[],⟨7796752,-9013068,0,95,0,0⟩,3439481,0⟩,
  ⟨[.four,.tri,.swap],⟨475644,6739725,0,2286,0,0⟩,609,0⟩]

def line267 : List Entry := [
  ⟨[.tri],⟨24,100000000,9773807,3,17459744,0⟩,13,0⟩,
  ⟨[.four,.tri,.tri],⟨100000000,100000000,0,10,60,0⟩,5,0⟩,
  ⟨[.tri,.swap],⟨-93025334,-83901963,0,0,0,0⟩,0,0⟩,
  ⟨[],⟨0,-68682414,0,0,0,0⟩,0,0⟩]

def line268 : List Entry := [
  ⟨[.tri],⟨13449629,-4704252,2935176,308,106,0⟩,48,0⟩,
  ⟨[.tri,.tri],⟨-2057048,14136482,0,131,1221,0⟩,39,0⟩,
  ⟨[.tri,.four,.tri],⟨252,-977742,0,18,36,0⟩,28,0⟩,
  ⟨[.four,.tri,.swap],⟨-4056766,5728543,0,121,0,0⟩,35,0⟩]

def line269 : List Entry := [
  ⟨[.tri,.four],⟨-14820161,13688217,5364868,6,38,98⟩,7,0⟩,
  ⟨[.tri],⟨393,-7053989,0,5,12701392,0⟩,11,0⟩,
  ⟨[.tri,.four,.tri],⟨108,-19361999,0,6,23,0⟩,17,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,63,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨15530161,18405129,0,5,0,0⟩,10,0⟩]

def line270 : List Entry := [
  ⟨[.tri,.swap,.four],⟨8137520,8238582,22329822,3868580,0,4168289⟩,4224047,0⟩,
  ⟨[.tri,.tri],⟨-8205220,9044635,0,3614690,1902271,0⟩,1941839,0⟩,
  ⟨[.tri,.four,.tri],⟨2738394,-1845182,0,1258458,1591405,0⟩,2366010,0⟩,
  ⟨[.tri],⟨0,0,0,0,7974174,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,4582042,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨16948037,592046,0,1716127,0,0⟩,1676173,0⟩]

def line271 : List Entry := [
  ⟨[.tri],⟨5885463,8211570,7453706,103,170,0⟩,129,8305575⟩,
  ⟨[.tri,.four],⟨7595169,12402151,0,210,159,41214⟩,160,0⟩,
  ⟨[.tri,.tri,.four],⟨6894,-7599975,0,107,0,5024599⟩,130,0⟩,
  ⟨[.four],⟨0,0,0,0,0,4996902⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,41116,0⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,40958,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,8804,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-13313826,11057878,0,105,0,0⟩,358,0⟩]

def line272 : List Entry := [
  ⟨[.four,.tri,.swap],⟨-5322930,8291930,4760366,24,51,0⟩,41,0⟩,
  ⟨[.swap],⟨5627221,95523430,0,25,0,0⟩,117,0⟩,
  ⟨[.tri,.swap],⟨11596334,503968,0,18,0,0⟩,50,0⟩,
  ⟨[],⟨0,-100000000,0,0,0,0⟩,0,0⟩]

def line273 : List Entry := [
  ⟨[.swap],⟨3244400,100000000,1213282,264,0,0⟩,52,0⟩,
  ⟨[.four,.tri,.swap],⟨99041855,97887809,0,1148759,0,0⟩,55,0⟩,
  ⟨[.tri,.swap],⟨-100000000,-100000000,0,0,0,0⟩,0,0⟩,
  ⟨[],⟨0,-98601233,0,0,0,0⟩,0,0⟩]

def line274 : List Entry := [
  ⟨[.four,.swap,.tri],⟨96,-3523345,3645192,24,2129948,0⟩,42,0⟩,
  ⟨[.four,.tri,.swap],⟨-19774681,19535852,0,115,129,0⟩,82,0⟩,
  ⟨[],⟨10208678,6503560,0,12,0,0⟩,22,0⟩,
  ⟨[.tri,.swap],⟨16548495,1498132,0,72,0,0⟩,35,0⟩]

def line275 : List Entry := [
  ⟨[.four,.swap,.tri],⟨10464479,-5347082,3456134,18,46,0⟩,44,0⟩,
  ⟨[],⟨5160538,5068513,0,14,0,0⟩,53,0⟩,
  ⟨[.tri,.swap],⟨-3190233,-800508,0,35,0,0⟩,130,0⟩,
  ⟨[.four,.tri,.swap],⟨-3794795,-4471769,0,20,0,0⟩,29,0⟩]

def line276 : List Entry := [
  ⟨[.four],⟨7312,-9547303,13442296,114,0,310⟩,186,0⟩,
  ⟨[.four,.tri],⟨-394630,11094443,0,143,225,0⟩,189,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,307,0⟩,0,0⟩,
  ⟨[],⟨20332834,-17770036,0,190,0,0⟩,296,0⟩,
  ⟨[.four,.tri,.swap],⟨13657236,3203771,0,486,0,0⟩,985,0⟩]

def line277 : List Entry := [
  ⟨[.tri,.swap,.four],⟨849660,89149043,3565817,73,0,8239947⟩,71,0⟩,
  ⟨[.four,.tri,.swap],⟨-17518612,16924735,0,28,157,0⟩,37,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,3620914,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨13722185,5375250,0,50,0,0⟩,108,0⟩,
  ⟨[],⟨0,-100000000,0,0,0,0⟩,0,0⟩]

def line278 : List Entry := [
  ⟨[.tri,.swap,.four],⟨6409727,86983294,10799314,71,0,597⟩,247,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,511,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨20416068,1914662,0,137,0,0⟩,280,0⟩,
  ⟨[.four,.tri,.swap],⟨-4107721,1896781,0,6582074,0,0⟩,163,0⟩,
  ⟨[],⟨0,-100000000,0,0,0,0⟩,0,0⟩]

def line279 : List Entry := [
  ⟨[.swap],⟨12016631,95968340,13884584,300,0,0⟩,477,1787555⟩,
  ⟨[.four,.swap],⟨8569860,1432980,0,301,0,3026193⟩,457,0⟩,
  ⟨[.tri,.tri,.four],⟨0,-100000000,0,0,0,508733⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,1344044,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,957237,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨4508812,11663146,0,3063156,0,0⟩,200,0⟩]

def line280 : List Entry := [
  ⟨[.four,.swap,.tri],⟨1555,-9277195,4059587,10,17,25⟩,21,0⟩,
  ⟨[.four,.tri,.swap],⟨-15992490,20028734,0,22,21,0⟩,15,0⟩,
  ⟨[.tri],⟨0,0,0,0,30,0⟩,0,0⟩,
  ⟨[],⟨22716310,-9135830,0,13,0,0⟩,29,0⟩,
  ⟨[.tri,.swap],⟨3423378,-6930563,0,29,0,0⟩,14,0⟩]

def line281 : List Entry := [
  ⟨[.four,.swap,.tri],⟨1542741,9644855,3460818,5838307,4087843,0⟩,1925,0⟩,
  ⟨[],⟨8391606,-1793779,0,1416,0,0⟩,556,0⟩,
  ⟨[.four,.tri,.swap],⟨90830669,92116035,0,1143,0,0⟩,559,0⟩,
  ⟨[.tri,.swap],⟨-100000000,-100000000,0,0,0,0⟩,0,0⟩]

def line282 : List Entry := [
  ⟨[.four,.swap,.tri],⟨4460477,-11689943,7840318,75,0,872317⟩,153,0⟩,
  ⟨[.tri,.four,.tri],⟨16107516,-13888929,0,1070004,4170,0⟩,254,0⟩,
  ⟨[.four,.tri,.swap],⟨-4274019,-622087,0,171,486,0⟩,258,0⟩,
  ⟨[.tri],⟨0,0,0,0,160,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨1733123,13269181,0,315,0,0⟩,113,0⟩]

def line283 : List Entry := [
  ⟨[.tri],⟨9856989,100000000,3506668,291,15,0⟩,16,0⟩,
  ⟨[.four,.tri,.swap],⟨98305374,99151938,0,929355,0,0⟩,16,0⟩,
  ⟨[.tri,.swap],⟨-100000000,-100000000,0,0,0,0⟩,0,0⟩,
  ⟨[],⟨0,-99853163,0,0,0,0⟩,0,0⟩]

def line284 : List Entry := [
  ⟨[.four,.swap,.tri],⟨46481,-9708094,7780572,81381,63766,106702⟩,44417,0⟩,
  ⟨[.tri,.tri,.four],⟨4441375,-15497331,0,2523122,0,7282425⟩,1287110,0⟩,
  ⟨[.four,.tri,.swap],⟨-14358557,18435215,0,83331,112369,0⟩,63284,0⟩,
  ⟨[.tri],⟨0,0,0,0,33608,0⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,2032992,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨13725542,4131318,0,4333963,0,0⟩,52609,0⟩]

def line285 : List Entry := [
  ⟨[.tri,.swap,.four],⟨2161844,6716105,22478190,7070907,0,1798119⟩,3233141,0⟩,
  ⟨[.tri,.four,.tri],⟨7316146,-9372389,0,3510074,1512302,0⟩,1907362,0⟩,
  ⟨[.tri],⟨0,0,0,0,3429905,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,2390972,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨20261496,4082875,0,599868,0,0⟩,7847214,0⟩,
  ⟨[.four,.tri,.swap],⟨-5643838,2345890,0,1000042,0,0⟩,2628917,0⟩]

def line286 : List Entry := [
  ⟨[.tri],⟨11033753,-2397378,19902572,164,178254,0⟩,5507732,47464⟩,
  ⟨[.swap,.four],⟨5388835,-262520,0,168,0,359062⟩,133019,0⟩,
  ⟨[.four,.swap],⟨5681714,7334333,0,160,0,182384⟩,3218682,0⟩,
  ⟨[.tri,.swap,.four],⟨0,0,0,0,0,8667734⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,4059701,0⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,153061,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,377517,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨1917489,8769264,0,4382010,0,0⟩,1616,0⟩]

def line287 : List Entry := [
  ⟨[.tri,.swap,.four],⟨7690194,88639978,5868420,86,0,503⟩,209,1347⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,483,1212⟩,0,0⟩,
  ⟨[],⟨0,-100000000,0,0,0,8023⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨1704486,10913186,0,2809050,108,0⟩,106,0⟩,
  ⟨[.tri],⟨0,0,0,0,4582,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨1810519,-3042275,0,2497374,0,0⟩,115,0⟩]

def line288 : List Entry := [
  ⟨[.tri,.swap,.four],⟨2720088,89493057,6863896,3049713,0,814772⟩,633,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,1357991,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨100000000,100000000,0,493,0,0⟩,8722813,0⟩,
  ⟨[.tri,.swap],⟨-98438678,-97475249,0,0,0,0⟩,0,0⟩,
  ⟨[],⟨0,-100000000,0,0,0,0⟩,0,0⟩]

def line289 : List Entry := [
  ⟨[.four,.tri,.swap],⟨2823071,24356788,3897322,11,11,20⟩,10,19553479⟩,
  ⟨[.tri,.swap],⟨-2476755,7543213,0,21,16,77⟩,9,0⟩,
  ⟨[.four,.tri,.four],⟨0,0,0,0,20,2029844⟩,0,0⟩,
  ⟨[.swap],⟨-12186979,-18867672,0,16,27,0⟩,11,0⟩,
  ⟨[.four,.four],⟨0,0,0,0,0,111⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,40,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,121,0⟩,0,0⟩,
  ⟨[],⟨120,8864510,0,7,0,0⟩,21,0⟩]

def line290 : List Entry := [
  ⟨[.four,.tri,.swap],⟨82640315,100000000,7509972,14075,0,1033⟩,273,3780⟩,
  ⟨[.four,.tri,.four],⟨0,0,0,0,364,489⟩,0,0⟩,
  ⟨[.four,.four],⟨-100000000,-59762082,0,0,0,3123⟩,0,0⟩,
  ⟨[.swap],⟨8927837,-2830300,0,284,339,0⟩,264,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,477,0⟩,0,0⟩,
  ⟨[],⟨27187041,-4762153,0,225,0,0⟩,331,0⟩]

def line291 : List Entry := [
  ⟨[.four,.swap],⟨-17016563,11764584,6715165,71,91,0⟩,105,17735889⟩,
  ⟨[.four,.four,.swap],⟨5164113,18294495,0,120,184,524⟩,77,0⟩,
  ⟨[.tri],⟨-4146266,-2529562,0,51,0,1809⟩,103,0⟩,
  ⟨[.four,.swap,.four],⟨0,0,0,0,0,4335746⟩,0,0⟩,
  ⟨[.swap],⟨0,0,0,0,1659,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,7843470,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,79,0⟩,0,0⟩,
  ⟨[],⟨2866507,-12834121,0,36,0,0⟩,237,0⟩]

def line292 : List Entry := [
  ⟨[.four,.swap],⟨-30903465,42709898,22485918,8351225,10655,0⟩,7118453,8295927⟩,
  ⟨[.tri],⟨4135680,909099,0,13659,0,4272⟩,4946,0⟩,
  ⟨[.four,.tri,.four],⟨6250434,17844398,0,3043,0,16162⟩,24415,0⟩,
  ⟨[.four,.four],⟨0,0,0,0,0,1271458⟩,0,0⟩,
  ⟨[.swap],⟨0,0,0,0,5126,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,6948,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,13349990,0⟩,0,0⟩,
  ⟨[],⟨41148558,-4641545,0,9372,0,0⟩,32510,0⟩]

def line293 : List Entry := [
  ⟨[.four,.tri],⟨-13672062,19000254,8133602,6885363,7012,0⟩,4139,10722689⟩,
  ⟨[.four,.tri,.four],⟨100000000,94675928,0,605,0,31536⟩,2828,0⟩,
  ⟨[.four,.four],⟨0,0,0,0,0,26277⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,19890,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,14080,0⟩,0,0⟩,
  ⟨[],⟨15698101,-6275691,0,383,0,0⟩,421889,0⟩,
  ⟨[.swap],⟨-97418108,-100000000,0,0,0,0⟩,0,0⟩]

def line294 : List Entry := [
  ⟨[.tri,.swap],⟨-9010082,16862805,1404539,10,9,81⟩,8,0⟩,
  ⟨[.four,.tri,.swap],⟨-24535475,32606707,0,6,37,8540564⟩,10,0⟩,
  ⟨[.swap],⟨28515811,-10244938,0,7,47,0⟩,8,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,54,0⟩,0,0⟩,
  ⟨[.four,.tri,.tri],⟨0,0,0,0,113,0⟩,0,0⟩,
  ⟨[],⟨137,-1316546,0,5,0,0⟩,9,0⟩]

def line295 : List Entry := [
  ⟨[.tri,.swap],⟨-18154926,20679767,15709961,145,230,913⟩,367,0⟩,
  ⟨[.four,.tri,.swap],⟨-23680946,34876292,0,226,0,751⟩,15011500,0⟩,
  ⟨[.swap],⟨20527974,6436720,0,520,632,0⟩,405,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,986,0⟩,0,0⟩,
  ⟨[.four,.tri,.tri],⟨0,0,0,0,1343502,0⟩,0,0⟩,
  ⟨[],⟨44221515,-8820247,0,1038,0,0⟩,887,0⟩]

def line296 : List Entry := [
  ⟨[.tri,.swap],⟨16563581,20016117,4130940,60,165,3806867⟩,58,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,434,3310333⟩,0,0⟩,
  ⟨[.swap],⟨-2790007,-14960794,0,49,111,0⟩,80,0⟩,
  ⟨[.four,.tri,.tri],⟨-32335896,19541666,0,72,94,0⟩,94,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,155,0⟩,0,0⟩,
  ⟨[],⟨21771084,-1708907,0,29,0,0⟩,79,0⟩]

def line297 : List Entry := [
  ⟨[.tri,.swap],⟨-2995703,5185765,1593789,6,23,7264213⟩,9,0⟩,
  ⟨[.swap],⟨-3744905,-27757738,0,14,17,0⟩,8,0⟩,
  ⟨[.four,.tri,.swap],⟨3369260,-2316357,0,17,91336,0⟩,10,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,45,0⟩,0,0⟩,
  ⟨[],⟨119,5221211,0,7,0,0⟩,15,0⟩]

def line298 : List Entry := [
  ⟨[.tri,.swap],⟨-26020412,7760226,4610041,4680222,59,88⟩,46,0⟩,
  ⟨[.swap],⟨-6159993,-4895623,0,360,87,0⟩,71,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,85,0⟩,0,0⟩,
  ⟨[],⟨27623496,2643654,0,239,0,0⟩,244,0⟩,
  ⟨[.four,.tri,.swap],⟨8577367,-28455255,0,6863709,0,0⟩,43,0⟩]

def line299 : List Entry := [
  ⟨[.tri,.swap],⟨-14767359,27593193,20615721,15519064,3100926,5779203⟩,2999014,0⟩,
  ⟨[.swap],⟨-27158402,20723539,0,87701,353855,0⟩,15173873,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,2106621,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,10185318,0⟩,0,0⟩,
  ⟨[],⟨43411390,-6502818,0,30644,0,0⟩,60624,0⟩,
  ⟨[.four,.tri,.swap],⟨44263,-18410369,0,56929,0,0⟩,67953,0⟩]

def line300 : List Entry := [
  ⟨[.tri,.swap],⟨4929163,12369556,6382032,290,54461,20137218⟩,6010799,0⟩,
  ⟨[.swap],⟨-23693918,30994034,0,1036,1395,0⟩,1356,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,1264,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,11678575,0⟩,0,0⟩,
  ⟨[],⟨17565863,-18455569,0,276,0,0⟩,784,0⟩,
  ⟨[.four,.tri,.swap],⟨-27390161,5668663,0,915,0,0⟩,6656879,0⟩]

def line301 : List Entry := [
  ⟨[.tri,.swap],⟨-12022291,10729724,4981661,3235751,95,7925572⟩,74,0⟩,
  ⟨[.four],⟨-1478256,7508968,0,195,0,5577813⟩,74,0⟩,
  ⟨[.swap],⟨0,0,0,0,1594952,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,44456,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,8701695,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,803283,0⟩,0,0⟩,
  ⟨[],⟨21676888,-11223690,0,30,0,0⟩,97,0⟩,
  ⟨[.four,.tri,.swap],⟨-22473769,7550811,0,40,0,0⟩,84,0⟩]

def line302 : List Entry := [
  ⟨[.tri,.swap],⟨-15463369,19998652,388898,30,15,6411772⟩,12,0⟩,
  ⟨[.swap],⟨29928686,3508811,0,60,188,0⟩,13,0⟩,
  ⟨[.tri,.four,.tri],⟨35,482665,0,8,5512281,0⟩,52,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,265,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-25417812,12934533,0,57,0,0⟩,10,0⟩]

def line303 : List Entry := [
  ⟨[.tri,.swap],⟨-21033708,15287354,6764039,381,2826,16874632⟩,1332,0⟩,
  ⟨[.tri,.four],⟨0,0,0,0,1528,6736929⟩,0,0⟩,
  ⟨[.swap],⟨8008662,-4422213,0,1805,1636339,0⟩,1151,0⟩,
  ⟨[.tri,.four,.tri],⟨29091202,-3647506,0,542,7908,0⟩,1734,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,43639,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-24468269,896449,0,1995,0,0⟩,1371,0⟩]

def line304 : List Entry := [
  ⟨[.tri,.swap],⟨17810033,-13447215,2752232,16,39,22630561⟩,8,0⟩,
  ⟨[.tri,.swap,.four],⟨-52639508,32120364,0,7,18,8041877⟩,15,0⟩,
  ⟨[.tri,.four,.tri],⟨14881635,-17492242,0,5,36,0⟩,11,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,134,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,14815835,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-18660144,9985739,0,11,0,0⟩,8,0⟩]

def line305 : List Entry := [
  ⟨[.tri,.swap],⟨-2687134,-1365596,2891437,8,12,27⟩,9,25240150⟩,
  ⟨[.tri,.swap,.four],⟨-4763278,-7350717,0,11,18,56⟩,7,0⟩,
  ⟨[.tri,.four],⟨0,0,0,0,28,20216364⟩,0,0⟩,
  ⟨[.four],⟨0,0,0,0,0,279⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨173,10360952,0,7,39,0⟩,16,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,310,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,34,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-30778546,151936,0,6,0,0⟩,10,0⟩]

def line306 : List Entry := [
  ⟨[.four,.tri,.swap],⟨100000000,100000000,5911414,3363262,0,0⟩,818227,1920026⟩,
  ⟨[.four,.four],⟨-9616861,16261031,0,0,0,1883159⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,976866,0⟩,0,0⟩,
  ⟨[],⟨15948657,-3995320,0,950706,0,0⟩,521732,0⟩,
  ⟨[.swap],⟨-100000000,-100000000,0,0,0,0⟩,0,0⟩]

def line307 : List Entry := [
  ⟨[.tri,.swap],⟨100000000,100000000,4458788,302,0,1160199⟩,328,0⟩,
  ⟨[.four,.tri,.swap],⟨-7989725,14683285,0,243,3173610,0⟩,451,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,1245,0⟩,0,0⟩,
  ⟨[],⟨7556224,-12452953,0,165,0,0⟩,473,0⟩,
  ⟨[.swap],⟨-92756190,-93583020,0,0,0,0⟩,0,0⟩]

def line308 : List Entry := [
  ⟨[.tri],⟨-14290677,14115929,10621329,7386,0,1018⟩,116,0⟩,
  ⟨[.tri,.tri],⟨7561492,-22561575,0,101,131,0⟩,79,0⟩,
  ⟨[.four,.tri,.tri],⟨-1582531,10826968,0,8347211,8911860,0⟩,127,0⟩,
  ⟨[.swap],⟨0,0,0,0,198,0⟩,0,0⟩,
  ⟨[],⟨20520852,-9164417,0,45,0,0⟩,114,0⟩]

def line309 : List Entry := [
  ⟨[.tri],⟨7673242,-7537375,11581407,173,0,12274881⟩,117,0⟩,
  ⟨[.tri,.tri],⟨3171240,24275033,0,146,3760089,0⟩,81,0⟩,
  ⟨[.four,.tri,.tri],⟨-22304120,20880636,0,123,287,0⟩,261,0⟩,
  ⟨[.swap],⟨0,0,0,0,101,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,12725113,0⟩,0,0⟩,
  ⟨[],⟨11650547,-12735685,0,42,0,0⟩,1417,0⟩]

def line310 : List Entry := [
  ⟨[.tri,.swap],⟨91044581,95022243,8484849,667,0,13724⟩,1450,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,2002,0⟩,0,0⟩,
  ⟨[],⟨24336721,-13428116,0,3766710,0,0⟩,2204,0⟩,
  ⟨[.four,.tri,.swap],⟨-2135908,1314812,0,8458587,0,0⟩,1186,0⟩,
  ⟨[.swap],⟨-100000000,-100000000,0,0,0,0⟩,0,0⟩]

def line311 : List Entry := [
  ⟨[.tri],⟨-15889818,12365024,33160697,94007,0,16809397⟩,9356603,0⟩,
  ⟨[.tri,.tri],⟨292195,39961835,0,175209,1041758,0⟩,565743,0⟩,
  ⟨[.swap],⟨0,0,0,0,481660,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,6342286,0⟩,0,0⟩,
  ⟨[],⟨25956802,-169960,0,215368,0,0⟩,8919199,0⟩,
  ⟨[.four,.tri,.swap],⟨4023888,7266523,0,9661458,0,0⟩,18513840,0⟩]

def line312 : List Entry := [
  ⟨[.tri,.swap],⟨97823410,100000000,22660810,294,0,4206421⟩,1108,0⟩,
  ⟨[.four],⟨-100000000,-64394933,0,0,0,2294148⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,1562,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,4013,0⟩,0,0⟩,
  ⟨[],⟨26238976,-8704641,0,1178,0,0⟩,2927,0⟩,
  ⟨[.four,.tri,.swap],⟨17337206,10589927,0,1279,0,0⟩,8740707,0⟩]

def line313 : List Entry := [
  ⟨[.tri,.swap],⟨100000000,100000000,5448983,570,0,9329017⟩,154,0⟩,
  ⟨[.tri,.four,.tri],⟨5488470,-2744078,0,76,9801253,0⟩,169,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,320,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-13700089,9459516,0,81,0,0⟩,170,0⟩,
  ⟨[.swap],⟨-97297427,-92711795,0,0,0,0⟩,0,0⟩]

def line314 : List Entry := [
  ⟨[.tri,.four],⟨-12616691,27709047,26251352,126,481,7273254⟩,613,0⟩,
  ⟨[.tri],⟨6609284,-4338618,0,303,0,16217227⟩,526,0⟩,
  ⟨[.tri,.four,.tri],⟨6629766,2091683,0,191,13904354,0⟩,2201,0⟩,
  ⟨[.swap],⟨0,0,0,0,18113307,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,1405219,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-5807714,-2294735,0,21378104,0,0⟩,531,0⟩]

def line315 : List Entry := [
  ⟨[.tri,.swap],⟨92660652,100000000,18621132,453,0,6020544⟩,1195548,33094⟩,
  ⟨[.tri,.four],⟨0,0,0,0,4252,4435760⟩,0,0⟩,
  ⟨[.four],⟨-100000000,-63300237,0,0,0,2071⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨25041309,-1636002,0,1106273,10034260,0⟩,1979,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,2180,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨5387446,-4557388,0,1557870,0,0⟩,2173,0⟩]

def line316 : List Entry := [
  ⟨[.four,.tri,.swap],⟨-29810689,20780417,1916430,7,9,173⟩,8,0⟩,
  ⟨[.swap],⟨40881076,-16561235,0,6,25,0⟩,8,0⟩,
  ⟨[.tri,.swap],⟨-27893490,12594632,0,8,54,0⟩,6,0⟩,
  ⟨[.four,.tri,.tri],⟨0,0,0,0,1404760,0⟩,0,0⟩,
  ⟨[],⟨20209113,-15412723,0,4,0,0⟩,9,0⟩]

def line317 : List Entry := [
  ⟨[.four,.tri,.swap],⟨89750602,100000000,5234753,358,0,3837⟩,147,0⟩,
  ⟨[.swap],⟨13234350,3956315,0,155,295590,0⟩,91,0⟩,
  ⟨[.four,.tri,.tri],⟨0,0,0,0,210,0⟩,0,0⟩,
  ⟨[],⟨9800983,-1348119,0,73,0,0⟩,761,0⟩,
  ⟨[.tri,.swap],⟨-100000000,-89435736,0,0,0,0⟩,0,0⟩]

def line318 : List Entry := [
  ⟨[.swap],⟨4075074,-22037232,2820890,13,27,0⟩,21,0⟩,
  ⟨[.tri,.swap],⟨-3347609,6750716,0,26,1122972,0⟩,29,0⟩,
  ⟨[.four,.tri,.swap],⟨-7455044,-12411362,0,48,3599647,0⟩,29,0⟩,
  ⟨[],⟨9056989,3464215,0,10,0,0⟩,32,0⟩]

def line319 : List Entry := [
  ⟨[.swap],⟨1286753,480067,9310302,87,275,0⟩,54,0⟩,
  ⟨[.tri,.swap],⟨2081542,6174243,0,74,58,0⟩,39,0⟩,
  ⟨[],⟨2140063,14421531,0,50,0,0⟩,136,0⟩,
  ⟨[.four,.tri,.swap],⟨17765568,-19041935,0,1659,0,0⟩,71,0⟩]

def line320 : List Entry := [
  ⟨[.swap],⟨-15620814,25618340,11373984,12673940,507473,0⟩,1285861,0⟩,
  ⟨[.tri,.swap],⟨-5819841,-7962868,0,1660,2202467,0⟩,16162,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,14973,0⟩,0,0⟩,
  ⟨[],⟨36674024,-10391077,0,1417,0,0⟩,2847,0⟩,
  ⟨[.four,.tri,.swap],⟨-1142532,-10619000,0,3185519,0,0⟩,5161,0⟩]

def line321 : List Entry := [
  ⟨[.swap],⟨6175899,2190028,2653917,17,104,0⟩,21,0⟩,
  ⟨[.tri,.swap],⟨-3791394,10467098,0,31,74,0⟩,18,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,514,0⟩,0,0⟩,
  ⟨[],⟨4720272,-12114071,0,9,0,0⟩,67,0⟩,
  ⟨[.four,.tri,.swap],⟨-470870,-3189933,0,14,0,0⟩,50,0⟩]

def line322 : List Entry := [
  ⟨[.four,.swap],⟨-16294614,-7093980,4375578,43,279,1159⟩,350,0⟩,
  ⟨[.swap],⟨-6593049,2693378,0,181,645443,0⟩,223,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,2766281,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,2898076,0⟩,0,0⟩,
  ⟨[],⟨16579720,-16838713,0,49,0,0⟩,207,0⟩,
  ⟨[.four,.tri,.swap],⟨2532482,5169725,0,12924936,0,0⟩,1055,0⟩]

def line323 : List Entry := [
  ⟨[.swap],⟨27528110,-16922501,1310327,6,128,0⟩,4,0⟩,
  ⟨[.tri,.swap],⟨-12670870,-2859985,0,3,142,0⟩,7,0⟩,
  ⟨[.tri,.four,.tri],⟨44,-10205764,0,3,4021,0⟩,7,0⟩,
  ⟨[.four,.tri,.swap],⟨-11585814,31054427,0,6,26,0⟩,4,0⟩]

def line324 : List Entry := [
  ⟨[.swap],⟨14140428,16904847,13795608,6811005,1729694,0⟩,225,0⟩,
  ⟨[.tri,.swap],⟨-11311825,-2759498,0,5275821,364,0⟩,152,0⟩,
  ⟨[.tri,.four,.tri],⟨9529001,-3244113,0,54,33,0⟩,56,0⟩,
  ⟨[.four,.tri,.swap],⟨5450072,9787172,0,10914359,0,0⟩,51,0⟩]

def line325 : List Entry := [
  ⟨[.swap,.four],⟨42874274,-9944428,5657319,754,0,664211⟩,1187,0⟩,
  ⟨[.swap],⟨3396569,11766247,0,676,332131,0⟩,3319,0⟩,
  ⟨[.tri,.swap],⟨-16010560,5351681,0,4337,3929,0⟩,674,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,1766,0⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,1879,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-17133759,4457942,0,649,0,0⟩,4265,0⟩]

def line326 : List Entry := [
  ⟨[.tri,.swap,.four],⟨-10527515,11362760,2820420,6,43,9997826⟩,17,0⟩,
  ⟨[.tri,.swap],⟨-6657548,1020257,0,9,8334475,0⟩,8,0⟩,
  ⟨[.tri,.four,.tri],⟨215,-13438141,0,10,10,0⟩,8,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,116,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨5903367,6695325,0,13,0,0⟩,6,0⟩]

def line327 : List Entry := [
  ⟨[.swap],⟨1292976,1893335,5724331,32,39,0⟩,42,13693906⟩,
  ⟨[.four,.swap],⟨-22322190,6132069,0,37,60,744⟩,60,0⟩,
  ⟨[.swap,.four],⟨447,5723850,0,25,0,15929300⟩,44,0⟩,
  ⟨[.tri,.swap,.four],⟨0,0,0,0,0,1233⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,360,0⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,187,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,90046,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨5623433,10116137,0,66,0,0⟩,55,0⟩]

def line328 : List Entry := [
  ⟨[.swap],⟨-8160289,3447751,11960874,3320054,72,0⟩,18,0⟩,
  ⟨[.four,.tri,.swap],⟨11825693,-11128770,0,6377034,60,0⟩,33,0⟩,
  ⟨[],⟨21681956,-8365047,0,38,0,0⟩,61,0⟩,
  ⟨[.tri,.swap],⟨-5620180,-2838516,0,5956283,0,0⟩,57,0⟩]

def line329 : List Entry := [
  ⟨[.swap],⟨-1841693,1680943,8406710,121,537,0⟩,376,0⟩,
  ⟨[],⟨19779302,-4263965,0,106,0,0⟩,518,0⟩,
  ⟨[.four,.tri,.swap],⟨100000000,100000000,0,1536610,0,0⟩,407,0⟩,
  ⟨[.tri,.swap],⟨-97921526,-91937512,0,0,0,0⟩,0,0⟩]

def line330 : List Entry := [
  ⟨[.swap],⟨-10824728,28286060,10840819,210,14338889,0⟩,174,0⟩,
  ⟨[.four,.tri,.swap],⟨-8255725,-3622358,0,94,5779339,0⟩,2200940,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,2825200,0⟩,0,0⟩,
  ⟨[],⟨23669457,4597657,0,75,0,0⟩,1276498,0⟩,
  ⟨[.tri,.swap],⟨-13581303,7404379,0,14880177,0,0⟩,1007,0⟩]

def line331 : List Entry := [
  ⟨[.swap],⟨5021396,15455260,15355354,582,114,0⟩,61,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,94,0⟩,0,0⟩,
  ⟨[],⟨17452146,-2836929,0,68,0,0⟩,151,0⟩,
  ⟨[.tri,.swap],⟨-17209643,6724095,0,319536,0,0⟩,8606127,0⟩,
  ⟨[.four,.tri,.swap],⟨24309670,7996830,0,96,0,0⟩,142,0⟩]

def line332 : List Entry := [
  ⟨[.four],⟨-7480622,19224282,25174482,904090,0,1347545⟩,6170,0⟩,
  ⟨[.four,.tri],⟨6949493,-7019532,0,1156,3244,0⟩,1624,0⟩,
  ⟨[.swap],⟨0,0,0,0,1123810,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,1545697,0⟩,0,0⟩,
  ⟨[],⟨37397024,-12658251,0,2712,0,0⟩,412814,0⟩,
  ⟨[.four,.tri,.swap],⟨21037431,10690591,0,1765,0,0⟩,1770,0⟩]

def line333 : List Entry := [
  ⟨[.swap],⟨14510930,5265481,7576211,1670,7104573,0⟩,52,0⟩,
  ⟨[.tri,.four,.tri],⟨1060387,5718699,0,96,9764136,0⟩,130,0⟩,
  ⟨[.four,.tri,.swap],⟨147597,13506821,0,49,359,0⟩,82,0⟩,
  ⟨[.tri,.swap],⟨-13658584,-12446056,0,14798,0,0⟩,96,0⟩]

def line334 : List Entry := [
  ⟨[.swap],⟨-4490940,3111940,4727145,372,455,0⟩,498,0⟩,
  ⟨[.tri,.four,.tri],⟨30269218,-15796846,0,144,4948317,0⟩,355,0⟩,
  ⟨[.tri,.swap],⟨-19359779,-1365319,0,1111,0,0⟩,1235,0⟩,
  ⟨[.four,.tri,.swap],⟨-437655,15026667,0,1361506,0,0⟩,206,0⟩]

def line335 : List Entry := [
  ⟨[.swap,.four],⟨19515558,12340014,24123818,206,0,734⟩,15642814,0⟩,
  ⟨[.swap],⟨-453648,-11990170,0,11298796,8662251,0⟩,187,0⟩,
  ⟨[.four,.tri],⟨1052462,12552328,0,63,169,0⟩,138,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,4260543,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨4283757,-15430281,0,201,0,0⟩,124,0⟩]

def line336 : List Entry := [
  ⟨[.tri,.swap,.four],⟨5603206,13781088,1133082,12,12,15996476⟩,9,0⟩,
  ⟨[.tri,.four,.tri],⟨15269163,-4938276,0,9,15108528,0⟩,14,0⟩,
  ⟨[.four,.tri,.swap],⟨-38153641,22561291,0,6,162,0⟩,10,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,1611,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨-10992871,1804378,0,9,0,0⟩,7,0⟩]

def line337 : List Entry := [
  ⟨[.tri,.swap,.four],⟨-10160378,24268901,9382512,315,87,198⟩,47,0⟩,
  ⟨[.tri,.four,.tri],⟨25665215,-23019307,0,126,136,0⟩,73,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,106,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨-4994773,-11905503,0,149,0,0⟩,23,0⟩,
  ⟨[.four,.tri,.swap],⟨2390076,11086143,0,16238548,0,0⟩,44,0⟩]

def line338 : List Entry := [
  ⟨[.swap],⟨10255661,24316767,27230870,2467192,1781,0⟩,2561,1558563⟩,
  ⟨[.swap,.four],⟨30554042,9608402,0,3841,0,1092903⟩,8034236,0⟩,
  ⟨[.four,.swap],⟨-13577867,13999842,0,753,0,4745⟩,691,0⟩,
  ⟨[.tri,.swap,.four],⟨0,0,0,0,0,1788⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,586,0⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,9262040,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,1447,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨19276661,-5219038,0,1034,0,0⟩,481,0⟩]

def line339 : List Entry := [
  ⟨[.four,.swap,.tri],⟨-19344635,6817095,7889687,4157254,171,3949⟩,114,0⟩,
  ⟨[.four,.tri,.swap],⟨3049277,-12110320,0,622,768,0⟩,132,0⟩,
  ⟨[.swap],⟨0,0,0,0,171,0⟩,0,0⟩,
  ⟨[.tri],⟨0,0,0,0,9733771,0⟩,0,0⟩,
  ⟨[],⟨39288187,43604,0,57,0,0⟩,167,0⟩,
  ⟨[.tri,.swap],⟨-15712531,9308709,0,88,0,0⟩,2027,0⟩]

def line340 : List Entry := [
  ⟨[.swap],⟨-13601814,9069613,9542099,33282,7403101,0⟩,25105,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,5791500,0⟩,0,0⟩,
  ⟨[],⟨20342234,-4001758,0,3187,0,0⟩,13989,0⟩,
  ⟨[.four,.tri,.swap],⟨99414119,100000000,0,478061,0,0⟩,4134695,0⟩,
  ⟨[.tri,.swap],⟨-100000000,-91829490,0,0,0,0⟩,0,0⟩]

def line341 : List Entry := [
  ⟨[.four,.swap,.tri],⟨-4980397,27367807,23259660,9159314,0,1993059⟩,886,0⟩,
  ⟨[.tri,.four,.tri],⟨24601973,4917882,0,2077,5258903,0⟩,4962,0⟩,
  ⟨[.four,.tri,.swap],⟨6683684,6627958,0,1451,248,0⟩,287,0⟩,
  ⟨[.swap],⟨0,0,0,0,2038897,0⟩,0,0⟩,
  ⟨[.tri],⟨0,0,0,0,2341084,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨14249464,-3933704,0,440,0,0⟩,274,0⟩]

def line342 : List Entry := [
  ⟨[.swap],⟨-3092006,26664476,16637454,1637,75017,0⟩,1210,0⟩,
  ⟨[.tri,.four,.tri],⟨5674450,-4298300,0,851,2812000,0⟩,1635020,0⟩,
  ⟨[.tri],⟨0,0,0,0,16808319,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨5668389,7772013,0,857,0,0⟩,5620213,0⟩,
  ⟨[.four,.tri,.swap],⟨4571491,3740415,0,3240,0,0⟩,1815915,0⟩]

def line343 : List Entry := [
  ⟨[.swap,.four],⟨12472728,1429009,16801091,28,0,3245988⟩,490,0⟩,
  ⟨[.swap],⟨-9883309,-737701,0,27282690,25531747,0⟩,43,0⟩,
  ⟨[.four,.tri],⟨-21539106,4844745,0,28,169,0⟩,123,0⟩,
  ⟨[.tri],⟨0,0,0,0,2507163,0⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,548,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨5314891,-11643679,0,10180688,0,0⟩,42,0⟩]

def line344 : List Entry := [
  ⟨[.tri,.swap,.four],⟨-15161853,12899588,4506966,33,441,8019189⟩,68,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,207,666⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨20861197,2299870,0,52,10249039,0⟩,277,0⟩,
  ⟨[.four,.tri,.swap],⟨-8624604,6062041,0,103,182,0⟩,142,0⟩,
  ⟨[.tri],⟨0,0,0,0,459,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨-4078258,-5998953,0,87,0,0⟩,109,0⟩]

def line345 : List Entry := [
  ⟨[.tri,.swap,.four],⟨-17315867,24872490,17593296,1159,34236,24824835⟩,1460,0⟩,
  ⟨[.tri,.four,.tri],⟨26717696,3000552,0,601,2816800,0⟩,15276793,0⟩,
  ⟨[.tri],⟨0,0,0,0,13142517,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,19412,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨485264,430345,0,1677,0,0⟩,1043741,0⟩,
  ⟨[.four,.tri,.swap],⟨-23675448,8047691,0,1666,0,0⟩,609328,0⟩]

def line346 : List Entry := [
  ⟨[.swap],⟨6379735,-693335,7928962,769,435,0⟩,713,8541857⟩,
  ⟨[.four],⟨0,0,0,0,1516,3164⟩,0,0⟩,
  ⟨[.swap,.four],⟨21051829,2603288,0,91,0,529⟩,106,0⟩,
  ⟨[.four,.tri],⟨-15542238,5981238,0,185,448,0⟩,251,0⟩,
  ⟨[.tri,.swap,.four],⟨0,0,0,0,0,19766494⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,182,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,3176,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-20386663,-1225373,0,275,0,0⟩,94,0⟩]

def line347 : List Entry := [
  ⟨[.tri,.four,.tri],⟨54,5763118,8834527,9,135,8595761⟩,42,0⟩,
  ⟨[.swap],⟨16339076,-16573701,0,70,5365003,0⟩,14,0⟩,
  ⟨[.four,.tri,.swap],⟨-4347121,4592725,0,379,13,0⟩,12,0⟩,
  ⟨[.swap,.tri],⟨0,0,0,0,301026,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨-4168028,-864211,0,39,0,0⟩,13,0⟩]

def line348 : List Entry := [
  ⟨[.swap],⟨9048163,-905594,4352967,2863039,361,0⟩,362,0⟩,
  ⟨[.tri,.four,.tri],⟨1435128,-1516591,0,284,1663,0⟩,388,0⟩,
  ⟨[.four,.tri,.swap],⟨98534615,100000000,0,276,0,0⟩,566,0⟩,
  ⟨[.tri,.swap],⟨-100000000,-84424836,0,0,0,0⟩,0,0⟩]

def line349 : List Entry := [
  ⟨[.tri,.swap,.four],⟨5917546,-12701595,4422455,9,38,18176845⟩,8,0⟩,
  ⟨[.tri,.four,.tri],⟨25,18513164,0,5,16,9419847⟩,12,0⟩,
  ⟨[.four,.tri,.swap],⟨-26276030,-7405308,0,6,26,0⟩,9,0⟩,
  ⟨[.swap,.tri],⟨0,0,0,0,11867020,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,77,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨-8049324,20738725,0,9,0,0⟩,8,0⟩]

def line350 : List Entry := [
  ⟨[.tri,.swap,.four],⟨-1312244,26436308,12573192,34083,2854149,1604284⟩,118481,0⟩,
  ⟨[.swap,.tri],⟨910775,-5194106,0,25952,2064305,0⟩,10041903,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,2195294,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,390711,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨5457740,10648391,0,72743,0,0⟩,52774,0⟩,
  ⟨[.four,.tri,.swap],⟨4009676,8336388,0,4097560,0,0⟩,331026,0⟩]

def line351 : List Entry := [
  ⟨[.swap],⟨19184713,13096050,17828574,632,293,0⟩,236,29915⟩,
  ⟨[.swap,.four],⟨13262579,5566437,0,130,393,5608265⟩,319,0⟩,
  ⟨[.four,.swap],⟨3522967,3372001,0,842,0,1004⟩,324,0⟩,
  ⟨[.tri,.swap,.four],⟨0,0,0,0,0,532⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,430,0⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,546,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,302,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨2957366,2377136,0,262,0,0⟩,150,0⟩]

def line352 : List Entry := [
  ⟨[.tri,.swap,.four],⟨3898189,7245970,3268528,6,15,29⟩,12,21809560⟩,
  ⟨[.tri,.four,.tri],⟨21116795,-5198139,0,5,14,24⟩,9,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,30,2759007⟩,0,0⟩,
  ⟨[],⟨0,0,0,0,0,120⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-16087224,1351087,0,10,11,0⟩,8,0⟩,
  ⟨[.tri],⟨0,0,0,0,331,0⟩,0,0⟩,
  ⟨[.swap,.tri],⟨0,0,0,0,20,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨-25325655,4371697,0,9,0,0⟩,9,0⟩]

def line353 : List Entry := [
  ⟨[.tri,.swap,.four],⟨-1679468,9416186,3808513,2209,1318,15218000⟩,639,0⟩,
  ⟨[.tri,.four,.tri],⟨9547662,-11628297,0,6757,2948,0⟩,1071,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,4826,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨86418069,100000000,0,329,0,0⟩,384,0⟩,
  ⟨[.tri,.swap],⟨-100000000,-86679900,0,0,0,0⟩,0,0⟩]

def line354 : List Entry := [
  ⟨[.four,.tri,.swap],⟨-15988889,9396253,5488376,26,16,20⟩,16,0⟩,
  ⟨[.tri,.swap],⟨-2059094,-4046231,0,57,17,0⟩,13,0⟩,
  ⟨[.four,.tri,.tri],⟨0,0,0,0,18,0⟩,0,0⟩,
  ⟨[],⟨23804308,-5687743,0,12,0,0⟩,28,0⟩,
  ⟨[.swap],⟨-4403593,-4643163,0,19027710,0,0⟩,13,0⟩]

def line355 : List Entry := [
  ⟨[.four,.tri,.swap],⟨100000000,98810317,10604015,1218,0,2109152⟩,1264,0⟩,
  ⟨[.four,.tri,.tri],⟨0,0,0,0,1973,0⟩,0,0⟩,
  ⟨[],⟨9501150,-8850401,0,10093,0,0⟩,1331,0⟩,
  ⟨[.swap],⟨-191291,6692339,0,4674,0,0⟩,1980,0⟩,
  ⟨[.tri,.swap],⟨-84924994,-100000000,0,0,0,0⟩,0,0⟩]

def line356 : List Entry := [
  ⟨[.tri,.swap],⟨13831961,-1506668,2026981,44,374,0⟩,83,0⟩,
  ⟨[.four,.tri,.swap],⟨-17276311,11674466,0,134,452938,0⟩,147,0⟩,
  ⟨[],⟨3056583,8014174,0,16,0,0⟩,33,0⟩,
  ⟨[.swap],⟨-87679,-13873724,0,7829511,0,0⟩,30,0⟩]

def line357 : List Entry := [
  ⟨[.tri,.swap],⟨19506758,-395702,10597291,100,33,0⟩,27,0⟩,
  ⟨[],⟨496,2058217,0,2543,0,0⟩,29,0⟩,
  ⟨[.swap],⟨13270948,-3370533,0,113,0,0⟩,34,0⟩,
  ⟨[.four,.tri,.swap],⟨-10068207,-7316330,0,5817380,0,0⟩,34,0⟩]

def line358 : List Entry := [
  ⟨[.four,.tri],⟨-4183198,2944369,1887285,1310772,2980125,0⟩,4028,0⟩,
  ⟨[],⟨10705667,-6402962,0,488,0,0⟩,712,0⟩,
  ⟨[.four,.tri,.swap],⟨94357735,100000000,0,1021,0,0⟩,538,0⟩,
  ⟨[.swap],⟨-100000000,-99054771,0,0,0,0⟩,0,0⟩]

def line359 : List Entry := [
  ⟨[.four,.tri,.swap],⟨-4004555,16015070,4705203,7,34,110676⟩,10,0⟩,
  ⟨[.tri,.swap],⟨25278826,-12493145,0,12,784,0⟩,25,0⟩,
  ⟨[.tri,.four,.tri],⟨8047035,4434915,0,4,1527179,0⟩,12,0⟩,
  ⟨[.four,.tri,.tri],⟨0,0,0,0,1032,0⟩,0,0⟩,
  ⟨[.swap],⟨-19198081,10339149,0,6,0,0⟩,17,0⟩]

def line360 : List Entry := [
  ⟨[.four,.tri],⟨20465857,-7302784,23976651,154,0,1314⟩,129,0⟩,
  ⟨[.tri,.four,.tri],⟨17112112,-7769553,0,20175064,6871,0⟩,289,0⟩,
  ⟨[.four,.tri,.tri],⟨-4499510,20726155,0,780,1088,0⟩,16069129,0⟩,
  ⟨[.tri,.swap],⟨0,0,0,0,131,0⟩,0,0⟩,
  ⟨[.swap],⟨-2330411,1827303,0,312,0,0⟩,139,0⟩]

def line361 : List Entry := [
  ⟨[.four,.tri],⟨-6333570,13168362,14437742,170,338,530⟩,426,0⟩,
  ⟨[.swap,.four],⟨13711027,3470784,0,14947,0,409⟩,18823200,0⟩,
  ⟨[.four,.tri,.tri],⟨-1475323,2957598,0,1313588,3420853,0⟩,3775,0⟩,
  ⟨[.tri,.swap],⟨0,0,0,0,381,0⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,928,0⟩,0,0⟩,
  ⟨[.swap],⟨355353,4468370,0,10340342,0,0⟩,1338,0⟩]

def line362 : List Entry := [
  ⟨[.tri,.swap],⟨13117300,2674291,6556067,16,19,0⟩,18,0⟩,
  ⟨[.tri,.four,.tri],⟨3067073,-2556627,0,4510019,1187967,0⟩,46,0⟩,
  ⟨[.four,.tri,.swap],⟨-2480779,28670679,0,3681514,4466136,0⟩,44,0⟩,
  ⟨[.swap],⟨-8292248,-9036141,0,122,0,0⟩,19,0⟩]

def line363 : List Entry := [
  ⟨[.tri,.swap],⟨19627960,-781500,17522307,98,21,0⟩,26,0⟩,
  ⟨[.tri,.four,.tri],⟨578,-9037817,0,205,33,0⟩,31,0⟩,
  ⟨[.swap],⟨8852816,-1457950,0,140,0,0⟩,22,0⟩,
  ⟨[.four,.tri,.swap],⟨5034150,-4247666,0,15830501,0,0⟩,28,0⟩]

def line364 : List Entry := [
  ⟨[.swap,.four],⟨16281256,-8743749,18686446,26296,0,3778455⟩,3771191,0⟩,
  ⟨[.tri,.swap],⟨-3323857,8568895,0,30624,2801908,0⟩,88618,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,1672050,0⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,92141,0⟩,0,0⟩,
  ⟨[.swap],⟨6398051,8396092,0,233442,0,0⟩,7480304,0⟩,
  ⟨[.four,.tri,.swap],⟨-954395,18013546,0,230139,0,0⟩,8321561,0⟩]

def line365 : List Entry := [
  ⟨[.tri,.swap,.four],⟨1803361,-3268967,8618422,131,0,3118140⟩,478,0⟩,
  ⟨[.tri,.swap],⟨1542636,2960719,0,9080,1049,0⟩,245,0⟩,
  ⟨[.tri,.four,.tri],⟨481,-12861916,0,251,969099,0⟩,803,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,201,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨1577391,-7489986,0,19270615,0,0⟩,240,0⟩]

def line366 : List Entry := [
  ⟨[.tri,.swap],⟨-6165220,-5346093,8343341,791,1610,0⟩,389,460778⟩,
  ⟨[.four],⟨-16314645,5103098,0,788,0,447412⟩,388,0⟩,
  ⟨[.swap,.four],⟨9081754,-80482,0,904,0,8511390⟩,476,0⟩,
  ⟨[.tri,.swap,.four],⟨0,0,0,0,0,1779005⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,591,0⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,406,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,470,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨23051013,-4629592,0,1470,0,0⟩,118,0⟩]

def line367 : List Entry := [
  ⟨[],⟨594711,149390,2100999,199600,0,0⟩,877,0⟩,
  ⟨[.four,.tri,.swap],⟨100000000,100000000,0,331031,0,0⟩,1739,0⟩,
  ⟨[.swap],⟨-100000000,-100000000,0,0,0,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨4311046,-210119,0,0,0,0⟩,0,0⟩]

def line368 : List Entry := [
  ⟨[.tri,.four,.tri],⟨6563373,-4064542,1851653,1063511,4427438,0⟩,504,0⟩,
  ⟨[.four,.tri,.swap],⟨-1785180,4788961,0,167,640,0⟩,235,0⟩,
  ⟨[.tri,.swap],⟨93245356,100000000,0,160,0,0⟩,1485369,0⟩,
  ⟨[.swap],⟨-100000000,-98842000,0,0,0,0⟩,0,0⟩]

def line369 : List Entry := [
  ⟨[.tri,.four,.tri],⟨181,-1189826,3780094,5419472,1323,0⟩,449,0⟩,
  ⟨[.four,.tri,.tri],⟨-2453817,16128107,0,6259,6716419,0⟩,96,0⟩,
  ⟨[.swap],⟨9450681,-4985875,0,240,0,0⟩,128,0⟩,
  ⟨[.tri,.swap],⟨-7792193,-6783209,0,106,0,0⟩,40,0⟩]

def line370 : List Entry := [
  ⟨[.swap,.four],⟨3149697,-8562987,2712990,10,0,3582575⟩,39,0⟩,
  ⟨[.four,.tri],⟨-4019854,-250870,0,10,78,0⟩,33,0⟩,
  ⟨[.four,.tri,.tri],⟨-7080727,10101772,0,28,10602370,0⟩,53,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,517950,0⟩,0,0⟩,
  ⟨[.swap],⟨29932,4152817,0,27,0,0⟩,290,0⟩]

def line371 : List Entry := [
  ⟨[.tri,.four,.tri],⟨7288780,-5009926,7137106,2601446,509907,0⟩,1372,0⟩,
  ⟨[.tri,.swap],⟨100000000,100000000,0,139,0,0⟩,136,0⟩,
  ⟨[.four,.tri,.swap],⟨3238302,2851304,0,2552570,0,0⟩,771,0⟩,
  ⟨[.swap],⟨-96546620,-97852527,0,0,0,0⟩,0,0⟩]

def line372 : List Entry := [
  ⟨[.swap,.four],⟨464,-10302572,19578842,94,0,1139979⟩,967,0⟩,
  ⟨[.four,.tri],⟨14443868,3975718,0,97,604,0⟩,935,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,1235327,0⟩,0,0⟩,
  ⟨[.swap],⟨18700556,-12364812,0,314,0,0⟩,146,0⟩,
  ⟨[.four,.tri,.swap],⟨-1936533,5250704,0,23630017,0,0⟩,1067,0⟩]

def line373 : List Entry := [
  ⟨[],⟨2202649,7828026,17066004,1946226,0,0⟩,3332662,2449411⟩,
  ⟨[.tri,.four],⟨100000000,100000000,0,1271630,0,1941117⟩,1047521,0⟩,
  ⟨[.four],⟨-92767120,-89749664,0,0,0,2181322⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,1410711,0⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,2336992,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨15221067,3500753,0,1508786,0,0⟩,796170,0⟩]

def line374 : List Entry := [
  ⟨[.tri,.four,.tri],⟨16,4049835,3219450,15,43,2107989⟩,11,0⟩,
  ⟨[.four,.tri,.swap],⟨-9051337,22160271,0,6,8,70⟩,7,0⟩,
  ⟨[.tri,.swap],⟨24825199,-13214142,0,9,13,0⟩,5,0⟩,
  ⟨[.swap,.tri],⟨0,0,0,0,34,0⟩,0,0⟩,
  ⟨[.four,.tri,.tri],⟨0,0,0,0,62,0⟩,0,0⟩,
  ⟨[.swap],⟨-9833519,10625559,0,6,0,0⟩,6,0⟩]

def line375 : List Entry := [
  ⟨[.four,.tri,.swap],⟨100000000,99271056,12139032,330,0,4708⟩,211,0⟩,
  ⟨[.tri,.four,.tri],⟨95,8792364,0,21364669,617,0⟩,1371,0⟩,
  ⟨[.four,.tri,.tri],⟨0,0,0,0,413,0⟩,0,0⟩,
  ⟨[.swap],⟨7360129,-3057654,0,212,0,0⟩,229,0⟩,
  ⟨[.tri,.swap],⟨-90907475,-100000000,0,0,0,0⟩,0,0⟩]

def line376 : List Entry := [
  ⟨[.tri,.four,.tri],⟨17,-2290836,3825239,5,9,111⟩,9,0⟩,
  ⟨[.tri,.swap],⟨-4554181,13839137,0,7,2172808,0⟩,11,0⟩,
  ⟨[.four,.tri,.swap],⟨4717003,3689231,0,14,30,0⟩,7,0⟩,
  ⟨[.swap,.tri],⟨0,0,0,0,3626627,0⟩,0,0⟩,
  ⟨[.swap],⟨3600621,5571618,0,7,0,0⟩,8,0⟩]

def line377 : List Entry := [
  ⟨[.swap,.tri],⟨66,-201702,11956085,8279746,329,0⟩,925,0⟩,
  ⟨[.tri,.swap],⟨1441690,2925470,0,738,1278,0⟩,327,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,1945370,0⟩,0,0⟩,
  ⟨[.swap],⟨14751388,1764342,0,308,0,0⟩,313,0⟩,
  ⟨[.four,.tri,.swap],⟨-549429,3259584,0,5980405,0,0⟩,3028331,0⟩]

def line378 : List Entry := [
  ⟨[.swap,.four],⟨12793,1332974,11404655,1816,4052,7653397⟩,4440,0⟩,
  ⟨[.tri,.swap],⟨-4562513,8698392,0,1524,5976,0⟩,2108,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,17847,0⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,4680480,0⟩,0,0⟩,
  ⟨[.swap],⟨12345592,4637155,0,2404,0,0⟩,5562395,0⟩,
  ⟨[.four,.tri,.swap],⟨-1346534,7008982,0,2209,0,0⟩,4127530,0⟩]

def line379 : List Entry := [
  ⟨[.tri,.swap,.four],⟨6870396,2452163,12469256,6153,0,5149⟩,15171,0⟩,
  ⟨[.swap,.tri],⟨2340,-5046582,0,19728,13285,0⟩,9711721,0⟩,
  ⟨[.tri,.swap],⟨-11330745,18823721,0,4949118,13056331,0⟩,13108,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,15173,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,5162,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨5306297,-1523704,0,6528474,0,0⟩,15493,0⟩]

def line380 : List Entry := [
  ⟨[.swap,.tri],⟨61,4994886,8433618,28,61,0⟩,74,1612⟩,
  ⟨[.four,.swap],⟨7569180,401474,0,27,31,182⟩,33,0⟩,
  ⟨[.tri,.swap,.four],⟨3126476,-8442040,0,19,0,134⟩,20,0⟩,
  ⟨[.swap,.four],⟨0,0,0,0,0,2631693⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,206,0⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,4137205,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,48,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨3616949,13506528,0,30,0,0⟩,29,0⟩]

def line381 : List Entry := [
  ⟨[.tri,.four,.tri],⟨64,-11237572,8326448,1553239,29,39⟩,27,0⟩,
  ⟨[.four,.tri,.swap],⟨-9126743,8454542,0,480,39,0⟩,29,0⟩,
  ⟨[.swap,.tri],⟨0,0,0,0,27,0⟩,0,0⟩,
  ⟨[.swap],⟨14894648,-6721119,0,74,0,0⟩,36,0⟩,
  ⟨[.tri,.swap],⟨3846402,-680800,0,15679301,0,0⟩,27,0⟩]

def line382 : List Entry := [
  ⟨[.tri,.four,.tri],⟨545755,-2901255,6516593,2595,5044,0⟩,4103,0⟩,
  ⟨[.swap],⟨4215621,5404243,0,310,0,0⟩,3388970,0⟩,
  ⟨[.four,.tri,.swap],⟨100000000,100000000,0,1953,0,0⟩,597,0⟩,
  ⟨[.tri,.swap],⟨-91871540,-95945708,0,0,0,0⟩,0,0⟩]

def line383 : List Entry := [
  ⟨[.tri,.four,.tri],⟨93,-1291191,13014511,97,802,6893933⟩,2654,0⟩,
  ⟨[.tri,.swap,.four],⟨5981966,3347554,0,254,0,519⟩,638,0⟩,
  ⟨[.four,.tri,.swap],⟨2678536,1898634,0,11348990,13661847,0⟩,4682,0⟩,
  ⟨[.swap,.tri],⟨0,0,0,0,733,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,477,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨-4069586,10453016,0,1993,0,0⟩,735,0⟩]

def line384 : List Entry := [
  ⟨[.tri,.swap,.four],⟨14414118,12507747,24594693,61101,0,216906⟩,1795534,0⟩,
  ⟨[.swap,.tri],⟨46118,4194985,0,77170,106612,0⟩,8103750,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,5191326,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,213019,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨12353504,-3558604,0,650044,0,0⟩,102145,0⟩,
  ⟨[.four,.tri,.swap],⟨6459748,4440362,0,11910572,0,0⟩,4307334,0⟩]

def line385 : List Entry := [
  ⟨[.swap,.tri],⟨13884951,1804319,28416808,7568089,1227753,0⟩,1716281,2517363⟩,
  ⟨[.four],⟨5633586,15275336,0,5148263,0,4245868⟩,2279338,0⟩,
  ⟨[.tri,.four],⟨-5415100,15091287,0,2581417,0,1164842⟩,1011221,0⟩,
  ⟨[.tri,.swap,.four],⟨0,0,0,0,0,2068094⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,922766,0⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,1308352,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,2668974,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨24945776,-1612969,0,1262523,0,0⟩,794910,0⟩]

def line386 : List Entry := [
  ⟨[.tri,.swap,.four],⟨-4696656,-4553500,14694953,196,0,920⟩,509,1055521⟩,
  ⟨[.tri,.four,.tri],⟨13345103,-5612225,0,226,2387,969543⟩,53504,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,329,958⟩,0,0⟩,
  ⟨[],⟨0,0,0,0,0,740⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨-2139152,894361,0,19891038,542,0⟩,313,0⟩,
  ⟨[.tri],⟨0,0,0,0,420,0⟩,0,0⟩,
  ⟨[.swap,.tri],⟨0,0,0,0,752,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨9836874,3680226,0,8269494,0,0⟩,313,0⟩]

def line387 : List Entry := [
  ⟨[.tri,.swap,.four],⟨4162044,2275936,8971913,37528,0,3455462⟩,2917,0⟩,
  ⟨[.tri,.four,.tri],⟨5443377,-14376817,0,33168,2126377,0⟩,2916,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,2331479,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨95550678,100000000,0,3036,0,0⟩,9310850,0⟩,
  ⟨[.tri,.swap],⟨-100000000,-80968484,0,0,0,0⟩,0,0⟩]

def line388 : List Entry := [
  ⟨[.tri,.four,.tri],⟨6,-3425122,5786440,5,21,39⟩,12,5560671⟩,
  ⟨[.four,.tri,.swap],⟨-1133495,6625717,0,12,14,21⟩,11,0⟩,
  ⟨[.swap,.tri],⟨0,0,0,0,31,179⟩,0,0⟩,
  ⟨[.tri,.swap],⟨8021555,-6233179,0,16,21,0⟩,14,0⟩,
  ⟨[.tri,.four,.four],⟨0,0,0,0,0,1391594⟩,0,0⟩,
  ⟨[],⟨0,0,0,0,145,0⟩,0,0⟩,
  ⟨[.four,.tri,.tri],⟨0,0,0,0,21,0⟩,0,0⟩,
  ⟨[.swap],⟨625201,9662119,0,12,0,0⟩,12,0⟩]

def line389 : List Entry := [
  ⟨[.tri,.four,.tri],⟨3896178,950807,11052741,4219435,478906,0⟩,609616,565258⟩,
  ⟨[.four,.tri,.swap],⟨100000000,100000000,0,461928,0,410842⟩,447106,0⟩,
  ⟨[.tri,.four,.four],⟨0,0,0,0,0,513864⟩,0,0⟩,
  ⟨[],⟨0,0,0,0,481468,0⟩,0,0⟩,
  ⟨[.four,.tri,.tri],⟨0,0,0,0,367681,0⟩,0,0⟩,
  ⟨[.swap],⟨12081340,347620,0,6750799,0,0⟩,390096,0⟩,
  ⟨[.tri,.swap],⟨-99728360,-97501504,0,0,0,0⟩,0,0⟩]

def line390 : List Entry := [
  ⟨[.swap,.tri],⟨16,-5735366,4899180,4275,245,4347947⟩,197,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,191,14877330⟩,0,0⟩,
  ⟨[.tri,.swap],⟨-12000245,18996833,0,82,2715523,0⟩,306,0⟩,
  ⟨[.four,.tri,.swap],⟨-1739551,4898840,0,596,4757078,0⟩,175,0⟩,
  ⟨[],⟨0,0,0,0,123,0⟩,0,0⟩,
  ⟨[.swap],⟨-715158,990601,0,749,0,0⟩,101,0⟩]

def line391 : List Entry := [
  ⟨[.swap,.tri],⟨344,-7662844,17425585,14480795,16855486,4762333⟩,2365229,0⟩,
  ⟨[.tri,.swap],⟨-13574198,17571937,0,2853,9843,0⟩,10071,0⟩,
  ⟨[],⟨0,0,0,0,6450602,0⟩,0,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,2310,0⟩,0,0⟩,
  ⟨[.swap],⟨-2752272,5496853,0,6633878,0,0⟩,9588,0⟩,
  ⟨[.four,.tri,.swap],⟨10464032,-12702549,0,8051700,0,0⟩,1221,0⟩]

def line392 : List Entry := [
  ⟨[.swap,.four],⟨1309420,-7703554,5071417,233,1689,12599206⟩,2622,0⟩,
  ⟨[.four,.tri],⟨-6111368,10156910,0,166,155524,0⟩,1596,0⟩,
  ⟨[.tri,.four,.tri],⟨0,0,0,0,1574228,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨100000000,100000000,0,883,0,0⟩,482,0⟩,
  ⟨[.swap],⟨-96855522,-97114420,0,0,0,0⟩,0,0⟩]

def line393 : List Entry := [
  ⟨[.tri,.four,.tri],⟨18594,-844436,2577975,2299607,1675268,0⟩,128733,0⟩,
  ⟨[.four,.tri,.swap],⟨100000000,100000000,0,282198,0,0⟩,140204,0⟩,
  ⟨[.swap],⟨-100000000,-100000000,0,0,0,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨2866097,3599443,0,0,0,0⟩,0,0⟩]

def line394 : List Entry := [
  ⟨[.four,.tri,.swap],⟨-1132034,7496531,3607941,7,12,19⟩,11,1913148⟩,
  ⟨[.tri,.swap],⟨5004728,-10535571,0,12,9,16⟩,7,0⟩,
  ⟨[.four,.tri,.four],⟨0,0,0,0,23,16129440⟩,0,0⟩,
  ⟨[.swap],⟨-6772763,-5680459,0,15,34,0⟩,10,0⟩,
  ⟨[.four,.four],⟨0,0,0,0,0,180⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,14,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,1442,0⟩,0,0⟩,
  ⟨[],⟨-6124476,12163911,0,8,0,0⟩,11,0⟩]

def line395 : List Entry := [
  ⟨[.four,.tri,.swap],⟨100000000,100000000,25430008,563,0,3952797⟩,12517552,4904⟩,
  ⟨[.four,.tri,.four],⟨0,0,0,0,1468887,4901⟩,0,0⟩,
  ⟨[.four,.four],⟨-67775033,-89582157,0,0,0,956282⟩,0,0⟩,
  ⟨[.swap],⟨-8055112,3535688,0,6542548,4957,0⟩,1817614,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,958177,0⟩,0,0⟩,
  ⟨[],⟨588257,10760830,0,13754727,0,0⟩,3937886,0⟩]

def line396 : List Entry := [
  ⟨[.four,.swap],⟨6020878,11974805,8282507,97,158,0⟩,118,4405143⟩,
  ⟨[.four,.four,.swap],⟨2831983,7828104,0,291,311,513⟩,204,0⟩,
  ⟨[.tri],⟨-4952166,-5177529,0,92,0,7516120⟩,71,0⟩,
  ⟨[.four,.swap,.four],⟨0,0,0,0,0,1469⟩,0,0⟩,
  ⟨[.swap],⟨0,0,0,0,97,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,507,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,198,0⟩,0,0⟩,
  ⟨[],⟨4880255,955835,0,113,0,0⟩,75,0⟩]

def line397 : List Entry := [
  ⟨[.four,.swap],⟨18814177,11976919,26150914,2276036,2154233,0⟩,5651628,6182163⟩,
  ⟨[.tri],⟨-29744517,24136101,0,2330272,0,1235161⟩,6959553,0⟩,
  ⟨[.four,.tri,.four],⟨16979759,7991234,0,1105446,0,3745066⟩,1240936,0⟩,
  ⟨[.four,.four],⟨0,0,0,0,0,4042347⟩,0,0⟩,
  ⟨[.swap],⟨0,0,0,0,2131868,0⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,1614489,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,684770,0⟩,0,0⟩,
  ⟨[],⟨18861067,-7095379,0,1418738,0,0⟩,738330,0⟩]

def line398 : List Entry := [
  ⟨[.four,.tri],⟨5562347,3152740,3852791,3871,8934,0⟩,299354,10257014⟩,
  ⟨[.four,.tri,.four],⟨81979577,100000000,0,2006,0,2409⟩,1933,0⟩,
  ⟨[.four,.four],⟨0,0,0,0,0,4082⟩,0,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,3200,0⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,1499,0⟩,0,0⟩,
  ⟨[],⟨10571085,-2068241,0,1440622,0,0⟩,1374,0⟩,
  ⟨[.swap],⟨-100000000,-98176747,0,0,0,0⟩,0,0⟩]

def line399 : List Entry := [
  ⟨[.tri,.swap],⟨-18756915,32930269,1039617,7,11,331806⟩,9,0⟩,
  ⟨[.four,.tri,.swap],⟨-13139733,-13258403,0,7,28,1287063⟩,8,0⟩,
  ⟨[.swap],⟨24987312,-32846326,0,6,18,0⟩,6,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,16905005,0⟩,0,0⟩,
  ⟨[.four,.tri,.tri],⟨0,0,0,0,39,0⟩,0,0⟩,
  ⟨[],⟨-9015637,17272188,0,6,0,0⟩,8,0⟩]

def line400 : List Entry := [
  ⟨[.tri,.swap],⟨2015904,17488671,40677671,41624,180556,235782⟩,1611572,0⟩,
  ⟨[.four,.tri,.swap],⟨11557974,8389288,0,40028,0,170743⟩,18491289,0⟩,
  ⟨[.swap],⟨-18119111,18332055,0,162201,9091634,0⟩,10196917,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,454408,0⟩,0,0⟩,
  ⟨[.four,.tri,.tri],⟨0,0,0,0,16137888,0⟩,0,0⟩,
  ⟨[],⟨7572230,15339035,0,27833471,0,0⟩,23890212,0⟩]

def line401 : List Entry := [
  ⟨[.tri,.swap],⟨-14771861,36760916,15538130,196,839,1080⟩,1166,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,2845276,1805⟩,0,0⟩,
  ⟨[.swap],⟨1635406,6384723,0,4480,1674,0⟩,15570252,0⟩,
  ⟨[.four,.tri,.tri],⟨5350920,-416789,0,4352,7127,0⟩,17748241,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,10191748,0⟩,0,0⟩,
  ⟨[],⟨231650,2066509,0,5608,0,0⟩,20690,0⟩]

def line402 : List Entry := [
  ⟨[.tri,.swap],⟨-3294578,17100696,2292817,5,48,9160366⟩,18,0⟩,
  ⟨[.swap],⟨6050360,-19057735,0,31,10,0⟩,8,0⟩,
  ⟨[.four,.tri,.swap],⟨-4202172,6203944,0,413732,10225238,0⟩,8,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,321,0⟩,0,0⟩,
  ⟨[],⟨-12476559,8527169,0,31,0,0⟩,9,0⟩]

def line403 : List Entry := [
  ⟨[.tri,.swap],⟨-1674521,7029303,11763356,162,185,204⟩,113,0⟩,
  ⟨[.swap],⟨-5932064,-3563921,0,525,228,0⟩,131,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,202,0⟩,0,0⟩,
  ⟨[],⟨-15794511,1303558,0,30703210,0,0⟩,384,0⟩,
  ⟨[.four,.tri,.swap],⟨32850356,-12696558,0,198,0,0⟩,58,0⟩]

def line404 : List Entry := [
  ⟨[.tri,.swap],⟨-17628735,27537560,11241892,8135345,1769352,2321376⟩,1838167,0⟩,
  ⟨[.swap],⟨-27852588,2979789,0,2370604,2401782,0⟩,2398267,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,2316196,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,4144699,0⟩,0,0⟩,
  ⟨[],⟨16590237,-1262019,0,1363199,0,0⟩,2501888,0⟩,
  ⟨[.four,.tri,.swap],⟨21845618,-189726,0,1371719,0,0⟩,7925118,0⟩]

def line405 : List Entry := [
  ⟨[.tri,.swap],⟨-802975,9017048,12486478,2515,13176,9954⟩,9458,0⟩,
  ⟨[.swap],⟨-10604933,18097819,0,10301543,15019,0⟩,56000,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,5362,0⟩,0,0⟩,
  ⟨[.four,.swap,.tri],⟨0,0,0,0,15622303,0⟩,0,0⟩,
  ⟨[],⟨550425,-10982911,0,6558,0,0⟩,7661,0⟩,
  ⟨[.four,.tri,.swap],⟨19601660,3722316,0,8636,0,0⟩,28388,0⟩]

def line406 : List Entry := [
  ⟨[.four,.swap],⟨-6514264,13136959,4526132,1317,469,1155⟩,443,0⟩,
  ⟨[.four,.swap,.tri],⟨4215463,1746057,0,1728,1237,0⟩,501,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,1154,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨100000000,100000000,0,264,0,0⟩,1144,0⟩,
  ⟨[],⟨-86393902,-99815911,0,0,0,0⟩,0,0⟩]

def line407 : List Entry := [
  ⟨[.tri,.swap],⟨-5400956,-7846340,2111959,25,10,130⟩,8,0⟩,
  ⟨[.swap],⟨-4922537,-4728032,0,43,8640066,0⟩,9,0⟩,
  ⟨[.tri,.four,.tri],⟨-12136293,17235288,0,6,97,0⟩,25,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,142,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨19099125,2883124,0,31,0,0⟩,7,0⟩]

def line408 : List Entry := [
  ⟨[.four,.tri,.swap],⟨100000000,100000000,9487475,2302419,0,0⟩,2655285,3269398⟩,
  ⟨[.four,.four],⟨7183628,13995458,0,0,0,2768889⟩,0,0⟩,
  ⟨[.four,.four,.tri],⟨0,0,0,0,2175218,0⟩,0,0⟩,
  ⟨[],⟨2010161,917566,0,1814821,0,0⟩,1934542,0⟩,
  ⟨[.swap],⟨-100000000,-100000000,0,0,0,0⟩,0,0⟩]

def line409 : List Entry := [
  ⟨[.tri,.swap],⟨87371683,96586397,10201845,232,0,711⟩,365,0⟩,
  ⟨[.four,.tri,.swap],⟨-18147763,21001695,0,22063605,26904820,0⟩,994,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,299,0⟩,0,0⟩,
  ⟨[],⟨15031635,-16191973,0,518,0,0⟩,136,0⟩,
  ⟨[.swap],⟨-100000000,-100000000,0,0,0,0⟩,0,0⟩]

def line410 : List Entry := [
  ⟨[.tri],⟨-15015689,21084094,22104831,911,0,5573⟩,22384476,0⟩,
  ⟨[.tri,.tri],⟨16868647,-18029374,0,276,470,0⟩,380,0⟩,
  ⟨[.four,.tri,.tri],⟨-7867941,13773506,0,34290612,26761084,0⟩,1557,0⟩,
  ⟨[.swap],⟨0,0,0,0,2167,0⟩,0,0⟩,
  ⟨[],⟨-10168811,-8842744,0,407,0,0⟩,464,0⟩]

def line411 : List Entry := [
  ⟨[.tri],⟨5601220,-5157310,7841655,24602,0,3695906⟩,25638,0⟩,
  ⟨[.tri,.tri],⟨-7868477,11099465,0,5306886,18309,0⟩,11847,0⟩,
  ⟨[.four,.tri,.tri],⟨-2090637,24573299,0,11609,7105107,0⟩,11984,0⟩,
  ⟨[.swap],⟨0,0,0,0,9400,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,15192674,0⟩,0,0⟩,
  ⟨[],⟨-5591516,-11118518,0,15433,0,0⟩,8787,0⟩]

def line412 : List Entry := [
  ⟨[.tri,.swap],⟨100000000,96099334,23284494,7777,0,35157⟩,30926,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,23015,0⟩,0,0⟩,
  ⟨[],⟨-17955084,14991811,0,19230756,0,0⟩,17685686,0⟩,
  ⟨[.four,.tri,.swap],⟨9656091,5054501,0,7976738,0,0⟩,7470399,0⟩,
  ⟨[.swap],⟨-76415738,-100000000,0,0,0,0⟩,0,0⟩]

def line413 : List Entry := [
  ⟨[.tri],⟨23524680,10266669,37309258,1223833,0,7531614⟩,8951884,0⟩,
  ⟨[.tri,.tri],⟨-1208143,23215849,0,1181596,4459853,0⟩,3740442,0⟩,
  ⟨[.swap],⟨0,0,0,0,4419899,0⟩,0,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,12359818,0⟩,0,0⟩,
  ⟨[],⟨-20591896,4821000,0,2565013,0,0⟩,3096296,0⟩,
  ⟨[.four,.tri,.swap],⟨24125568,16198851,0,5059118,0,0⟩,17229987,0⟩]

def line414 : List Entry := [
  ⟨[.four,.swap],⟨100000000,100000000,13536579,565,0,4709222⟩,1755,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,12123663,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨96718389,100000000,0,3018,0,0⟩,2084618,0⟩,
  ⟨[],⟨-100000000,-89382125,0,0,0,0⟩,0,0⟩,
  ⟨[.swap],⟨-81798007,-90340786,0,0,0,0⟩,0,0⟩]

def line415 : List Entry := [
  ⟨[.tri,.swap],⟨100000000,82050969,6839559,169,0,155⟩,137,0⟩,
  ⟨[.tri,.four,.tri],⟨-14808154,16211147,0,107,14872840,0⟩,104,0⟩,
  ⟨[.tri,.tri],⟨0,0,0,0,136,0⟩,0,0⟩,
  ⟨[.four,.tri,.swap],⟨3761377,11926257,0,89,0,0⟩,5347806,0⟩,
  ⟨[.swap],⟨-92075686,-100000000,0,0,0,0⟩,0,0⟩]

def line416 : List Entry := [
  ⟨[.swap],⟨6269809,-622858,6646479,40,48,0⟩,65,0⟩,
  ⟨[.tri,.swap],⟨-19905620,24440154,0,74,1523849,0⟩,106,0⟩,
  ⟨[.four,.tri,.swap],⟨4310761,-7149783,0,2020167,8259076,0⟩,36,0⟩,
  ⟨[],⟨9054002,-9962892,0,8908969,0,0⟩,77,0⟩]

def line417 : List Entry := [
  ⟨[.swap],⟨-5944186,14259517,8524386,1238,11863670,0⟩,572,0⟩,
  ⟨[.tri,.swap],⟨-8493231,6686088,0,6681199,2226857,0⟩,820,0⟩,
  ⟨[],⟨5131064,-3984474,0,1648926,0,0⟩,253,0⟩,
  ⟨[.four,.tri,.swap],⟨11109535,-6388653,0,117,0,0⟩,219,0⟩]

def line418 : List Entry := [
  ⟨[.swap],⟨-13307336,-808226,11198847,778845,1274255,0⟩,1260601,0⟩,
  ⟨[.tri,.swap],⟨-23036718,21773287,0,3634791,3193595,0⟩,1825353,0⟩,
  ⟨[.four,.tri],⟨0,0,0,0,14995473,0⟩,0,0⟩,
  ⟨[],⟨23283901,-8999976,0,2368879,0,0⟩,1195687,0⟩,
  ⟨[.four,.tri,.swap],⟨8919513,-4231101,0,1125694,0,0⟩,3699273,0⟩]

def line419 : List Entry := [
  ⟨[.tri,.swap],⟨-4183383,680615,2112402,163433,310,0⟩,292,0⟩,
  ⟨[.four,.swap,.tri],⟨3246164,6659507,0,188,16305,0⟩,256,0⟩,
  ⟨[.four,.tri,.swap],⟨100000000,94123099,0,276,0,0⟩,216,0⟩,
  ⟨[],⟨-93905598,-100000000,0,0,0,0⟩,0,0⟩]

def line420 : List Entry := [
  ⟨[.four,.tri,.swap],⟨100000000,100000000,501835,3,34,0⟩,4,0⟩,
  ⟨[],⟨-100000000,-100000000,0,0,0,0⟩,0,0⟩,
  ⟨[.swap],⟨-98745450,-90352322,0,0,0,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨100000000,100000000,0,0,0,0⟩,0,0⟩]

def line421 : List Entry := [
  ⟨[.four,.tri,.swap],⟨100000000,91572745,9604448,20694779,93,0⟩,57,0⟩,
  ⟨[.tri,.swap],⟨100000000,85768566,0,1128,0,0⟩,66,0⟩,
  ⟨[],⟨-89869213,-100000000,0,0,0,0⟩,0,0⟩,
  ⟨[.swap],⟨-99572197,-100000000,0,0,0,0⟩,0,0⟩]

def line422 : List Entry := [
  ⟨[.swap],⟨5883371,1682740,8189402,91785,520,0⟩,408,0⟩,
  ⟨[],⟨6146330,-6997039,0,6223,0,0⟩,344,0⟩,
  ⟨[.four,.tri,.swap],⟨100000000,98379917,0,5966664,0,0⟩,856,0⟩,
  ⟨[.tri,.swap],⟨-95500117,-100000000,0,0,0,0⟩,0,0⟩]

def line423 : List Entry := [
  ⟨[.four,.swap,.tri],⟨221442,4050968,8795421,8810403,4020727,0⟩,4159,0⟩,
  ⟨[.tri,.swap],⟨5315070,6094427,0,598,0,0⟩,6271289,0⟩,
  ⟨[.four,.tri,.swap],⟨100000000,98017447,0,2856,0,0⟩,747,0⟩,
  ⟨[],⟨-99573140,-100000000,0,0,0,0⟩,0,0⟩]

def line424 : List Entry := [
  ⟨[.four,.swap,.tri],⟨-393721,5035965,4032820,6248755,2178687,0⟩,1085920,0⟩,
  ⟨[.four,.tri,.swap],⟨100000000,100000000,0,882456,0,0⟩,1971674,0⟩,
  ⟨[],⟨-100000000,-100000000,0,0,0,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨1168097,1214214,0,0,0,0⟩,0,0⟩]

def line425 : List Entry := [
  ⟨[.four,.tri,.swap],⟨100000000,100000000,786190,576380,0,0⟩,603713,0⟩,
  ⟨[],⟨-100000000,-100000000,0,0,0,0⟩,0,0⟩,
  ⟨[.swap],⟨-98813488,-100000000,0,0,0,0⟩,0,0⟩,
  ⟨[.tri,.swap],⟨100000000,99775250,0,0,0,0⟩,0,0⟩]

def segment0v0 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line31 ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment0v18 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line28 ([] : List Entry) line27) (tabA line29 ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment0v19 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA line30 ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment0v20 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line23 line24 line22) (tabA line25 ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) line26) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment0v24 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line18 line19 ([] : List Entry)) (tabA ([] : List Entry) line20 ([] : List Entry)) (tabA line16 line17 line15)) (tabA (tabA line21 ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA line14 ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment0v26 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line9 line10 line8) (tabA line11 line12 ([] : List Entry)) (tabA line6 line7 line5)) (tabA (tabA line13 ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA line3 line4 line2) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA line1 ([] : List Entry) line0)))
def family0 : Arc → Arc → Arc → Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA segment0v0 nothing3 nothing3) (tabA nothing3 nothing3 nothing3) (tabA nothing3 nothing3 nothing3)) (tabA (tabA nothing3 nothing3 nothing3) (tabA nothing3 nothing3 nothing3) (tabA nothing3 nothing3 nothing3)) (tabA (tabA segment0v18 segment0v19 segment0v20) (tabA nothing3 nothing3 nothing3) (tabA segment0v24 nothing3 segment0v26)))
def segment1v0 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line133 line134 ([] : List Entry)) (tabA ([] : List Entry) line135 ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) line136 ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA line130 line131 ([] : List Entry)) (tabA ([] : List Entry) line132 ([] : List Entry)) (tabA line128 line129 line127)))
def segment1v18 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line101 line102 line100) (tabA line104 line105 line103) (tabA line98 line99 line97)) (tabA (tabA line107 line108 line106) (tabA line110 line111 line109) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA line92 line93 line91) (tabA line95 line96 line94) (tabA line89 line90 line88)))
def segment1v19 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line121 line122 ([] : List Entry)) (tabA line123 line124 ([] : List Entry)) (tabA line120 ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) line125 ([] : List Entry)) (tabA ([] : List Entry) line126 ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA line115 line116 line114) (tabA line118 line119 line117) (tabA line113 ([] : List Entry) line112)))
def segment1v20 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line79 line80 line78) (tabA line81 line82 ([] : List Entry)) (tabA line76 line77 line75)) (tabA (tabA line84 line85 line83) (tabA line86 line87 ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA line71 line72 line70) (tabA line73 line74 ([] : List Entry)) (tabA line68 line69 line67)))
def segment1v24 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line61 line62 ([] : List Entry)) (tabA ([] : List Entry) line63 ([] : List Entry)) (tabA line59 line60 line58)) (tabA (tabA line64 line65 ([] : List Entry)) (tabA ([] : List Entry) line66 ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA line55 line56 ([] : List Entry)) (tabA ([] : List Entry) line57 ([] : List Entry)) (tabA line53 line54 line52)))
def segment1v26 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line44 line45 line43) (tabA line46 line47 ([] : List Entry)) (tabA line41 line42 line40)) (tabA (tabA line48 line49 ([] : List Entry)) (tabA line50 line51 ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA line36 line37 line35) (tabA line38 line39 ([] : List Entry)) (tabA line33 line34 line32)))
def family1 : Arc → Arc → Arc → Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA segment1v0 nothing3 nothing3) (tabA nothing3 nothing3 nothing3) (tabA nothing3 nothing3 nothing3)) (tabA (tabA nothing3 nothing3 nothing3) (tabA nothing3 nothing3 nothing3) (tabA nothing3 nothing3 nothing3)) (tabA (tabA segment1v18 segment1v19 segment1v20) (tabA nothing3 nothing3 nothing3) (tabA segment1v24 nothing3 segment1v26)))
def segment2v0 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line273 ([] : List Entry) line272) (tabA line275 line276 line274) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA line278 line279 line277) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment2v1 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA line281 ([] : List Entry) line280) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA line283 ([] : List Entry) line282) (tabA line285 line286 line284) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment2v4 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA line288 ([] : List Entry) line287) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment2v6 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line248 line249 line247) (tabA line251 line252 line250) (tabA line246 ([] : List Entry) line245)) (tabA (tabA line255 line256 ([] : List Entry)) (tabA line257 line258 ([] : List Entry)) (tabA line253 line254 ([] : List Entry))) (tabA (tabA line241 ([] : List Entry) line240) (tabA line243 line244 line242) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment2v7 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line262 line263 line261) (tabA line265 line266 line264) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA line268 line269 ([] : List Entry)) (tabA line270 line271 ([] : List Entry)) (tabA line267 ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA line260 ([] : List Entry) line259) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment2v8 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line234 line235 line233) (tabA line236 line237 ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA line238 line239 ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA line229 line230 line228) (tabA line231 line232 ([] : List Entry)) (tabA line227 ([] : List Entry) line226)))
def segment2v18 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line201 ([] : List Entry) line200) (tabA line203 line204 line202) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA line206 line207 line205) (tabA line209 line210 line208) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment2v19 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA line212 ([] : List Entry) line211) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA line214 line215 line213) (tabA line217 line218 line216) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment2v20 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line191 line192 line190) (tabA line193 line194 ([] : List Entry)) (tabA line189 ([] : List Entry) line188)) (tabA (tabA line196 line197 line195) (tabA line198 line199 ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment2v21 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA line220 ([] : List Entry) line219) (tabA line222 line223 line221) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment2v22 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA line225 ([] : List Entry) line224) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment2v24 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line165 line166 line164) (tabA line168 line169 line167) (tabA line162 line163 line161)) (tabA (tabA line170 line171 ([] : List Entry)) (tabA line172 line173 ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA line157 ([] : List Entry) line156) (tabA line159 line160 line158) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment2v25 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line179 line180 line178) (tabA line182 line183 line181) (tabA line177 ([] : List Entry) line176)) (tabA (tabA line184 line185 ([] : List Entry)) (tabA line186 line187 ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA line175 ([] : List Entry) line174) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment2v26 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line148 line149 line147) (tabA line150 line151 ([] : List Entry)) (tabA line145 line146 line144)) (tabA (tabA line152 line153 ([] : List Entry)) (tabA line154 line155 ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA line140 line141 line139) (tabA line142 line143 ([] : List Entry)) (tabA line138 ([] : List Entry) line137)))
def family2 : Arc → Arc → Arc → Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA segment2v0 segment2v1 nothing3) (tabA nothing3 segment2v4 nothing3) (tabA segment2v6 segment2v7 segment2v8)) (tabA (tabA nothing3 nothing3 nothing3) (tabA nothing3 nothing3 nothing3) (tabA nothing3 nothing3 nothing3)) (tabA (tabA segment2v18 segment2v19 segment2v20) (tabA segment2v21 segment2v22 nothing3) (tabA segment2v24 segment2v25 segment2v26)))
def segment3v0 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line367 ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA line371 line372 ([] : List Entry)) (tabA ([] : List Entry) line373 ([] : List Entry)) (tabA line369 line370 line368)) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment3v2 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line357 line358 line356) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA line355 ([] : List Entry) line354)) (tabA (tabA line363 line364 line362) (tabA line365 line366 ([] : List Entry)) (tabA line360 line361 line359)) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment3v3 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA line382 ([] : List Entry) line381) (tabA line384 line385 line383) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment3v4 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA line387 ([] : List Entry) line386) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment3v5 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA line377 line378 line376) (tabA line379 line380 ([] : List Entry)) (tabA line375 ([] : List Entry) line374)) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment3v12 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA line393 ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment3v14 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA line391 line392 line390) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA line389 ([] : List Entry) line388)) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment3v18 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line329 ([] : List Entry) line328) (tabA line331 line332 line330) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA line334 line335 line333) (tabA line337 line338 line336) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment3v19 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA line340 ([] : List Entry) line339) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA line342 line343 line341) (tabA line345 line346 line344) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment3v20 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line319 line320 line318) (tabA line321 line322 ([] : List Entry)) (tabA line317 ([] : List Entry) line316)) (tabA (tabA line324 line325 line323) (tabA line326 line327 ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment3v21 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA line348 ([] : List Entry) line347) (tabA line350 line351 line349) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment3v22 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA line353 ([] : List Entry) line352) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment3v24 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line310 line311 ([] : List Entry)) (tabA ([] : List Entry) line312 ([] : List Entry)) (tabA line308 line309 line307)) (tabA (tabA line313 line314 ([] : List Entry)) (tabA ([] : List Entry) line315 ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA line306 ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment3v26 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line298 line299 line297) (tabA line300 line301 ([] : List Entry)) (tabA line295 line296 line294)) (tabA (tabA line302 line303 ([] : List Entry)) (tabA line304 line305 ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA line292 line293 line291) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA line290 ([] : List Entry) line289)))
def family3 : Arc → Arc → Arc → Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA segment3v0 nothing3 segment3v2) (tabA segment3v3 segment3v4 segment3v5) (tabA nothing3 nothing3 nothing3)) (tabA (tabA nothing3 nothing3 nothing3) (tabA segment3v12 nothing3 segment3v14) (tabA nothing3 nothing3 nothing3)) (tabA (tabA segment3v18 segment3v19 segment3v20) (tabA segment3v21 segment3v22 nothing3) (tabA segment3v24 nothing3 segment3v26)))
def segment4v0 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line425 ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment4v18 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line422 ([] : List Entry) line421) (tabA line423 ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment4v19 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA line424 ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment4v20 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line417 line418 line416) (tabA line419 ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) line420) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment4v24 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line412 line413 ([] : List Entry)) (tabA ([] : List Entry) line414 ([] : List Entry)) (tabA line410 line411 line409)) (tabA (tabA line415 ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA line408 ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))))
def segment4v26 : Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA line403 line404 line402) (tabA line405 line406 ([] : List Entry)) (tabA line400 line401 line399)) (tabA (tabA line407 ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry))) (tabA (tabA line397 line398 line396) (tabA ([] : List Entry) ([] : List Entry) ([] : List Entry)) (tabA line395 ([] : List Entry) line394)))
def family4 : Arc → Arc → Arc → Arc → Arc → Arc → List Entry :=
  (tabA (tabA (tabA segment4v0 nothing3 nothing3) (tabA nothing3 nothing3 nothing3) (tabA nothing3 nothing3 nothing3)) (tabA (tabA nothing3 nothing3 nothing3) (tabA nothing3 nothing3 nothing3) (tabA nothing3 nothing3 nothing3)) (tabA (tabA segment4v18 segment4v19 segment4v20) (tabA nothing3 nothing3 nothing3) (tabA segment4v24 nothing3 segment4v26)))
def lp : Data := fun w =>
  (tabB (tabB (tabB (tabB family0 family1) (tabB emptyRows family2)) (tabB (tabB emptyRows emptyRows) (tabB emptyRows family3))) (tabB (tabB (tabB emptyRows emptyRows) (tabB emptyRows emptyRows)) (tabB (tabB emptyRows emptyRows) (tabB emptyRows family4))))
    w.s.p w.s.q w.j.r w.k.r w.s.a w.j.b w.j.d w.k.b w.k.d w.m

theorem strict : rootSum noneX (lp noneX) < 0 := by decide +kernel
end Moments.Fifth

/- 9. Kernel reductions on all representatives -/

section
namespace Moments.Fifth
open Arc
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000
theorem test0 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,minus,minus⟩,minus⟩ = true := by decide +kernel
def yes0 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,minus,minus⟩,minus⟩, test0⟩
theorem test12 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,plus⟩,plus⟩ = true := by decide +kernel
def yes12 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,plus⟩,plus⟩, test12⟩
theorem test24 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨false,gap,gap⟩,plus⟩ = true := by decide +kernel
def yes24 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨false,gap,gap⟩,plus⟩, test24⟩
theorem test36 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,gap⟩,gap⟩ = true := by decide +kernel
def yes36 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,gap⟩,gap⟩, test36⟩
theorem test48 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes48 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,plus,gap⟩,gap⟩, test48⟩
theorem test60 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,gap,minus⟩,plus⟩ = true := by decide +kernel
def yes60 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,gap,minus⟩,plus⟩, test60⟩
theorem test72 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,gap⟩,plus⟩ = true := by decide +kernel
def yes72 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,gap⟩,plus⟩, test72⟩
theorem test84 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes84 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,plus,gap⟩,gap⟩, test84⟩
theorem test96 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,plus⟩,plus⟩ = true := by decide +kernel
def yes96 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,plus⟩,plus⟩, test96⟩
theorem test108 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def yes108 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,plus,gap⟩,plus⟩, test108⟩
theorem test120 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def yes120 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,gap,minus⟩,gap⟩, test120⟩
theorem test132 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,minus,plus⟩,plus⟩ = true := by decide +kernel
def yes132 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,minus,plus⟩,plus⟩, test132⟩
theorem test144 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def yes144 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,minus⟩, test144⟩
theorem test156 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,minus,gap⟩,minus⟩ = true := by decide +kernel
def yes156 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,minus,gap⟩,minus⟩, test156⟩
theorem test168 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def yes168 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,gap⟩, test168⟩
theorem test180 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def yes180 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,gap⟩,plus⟩, test180⟩
theorem test192 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def yes192 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,plus⟩, test192⟩
theorem test204 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def yes204 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,plus⟩, test204⟩
theorem test216 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,minus⟩ = true := by decide +kernel
def yes216 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,minus⟩, test216⟩
theorem test228 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,minus⟩ = true := by decide +kernel
def yes228 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,minus⟩, test228⟩
theorem test240 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,minus,gap⟩,minus⟩ = true := by decide +kernel
def yes240 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,minus,gap⟩,minus⟩, test240⟩
theorem test252 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def yes252 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,plus⟩, test252⟩
theorem test264 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,gap,plus⟩,minus⟩ = true := by decide +kernel
def yes264 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,gap,plus⟩,minus⟩, test264⟩
theorem test276 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def yes276 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,plus⟩, test276⟩
theorem test288 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def yes288 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,gap⟩, test288⟩
theorem test300 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def yes300 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,gap⟩, test300⟩
theorem test312 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def yes312 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,plus⟩, test312⟩
theorem test324 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes324 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,gap⟩, test324⟩
theorem test336 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,minus⟩ = true := by decide +kernel
def yes336 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,minus⟩, test336⟩
theorem test348 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,plus,gap⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes348 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,plus,gap⟩,⟨true,plus,gap⟩,gap⟩, test348⟩
theorem test360 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,minus⟩,gap⟩ = true := by decide +kernel
def yes360 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,minus⟩,gap⟩, test360⟩
theorem test372 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def yes372 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,plus⟩, test372⟩
theorem test384 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def yes384 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,gap⟩, test384⟩
theorem test396 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,minus⟩ = true := by decide +kernel
def yes396 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,minus⟩, test396⟩
theorem test408 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,minus,gap⟩,gap⟩ = true := by decide +kernel
def yes408 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,minus,gap⟩,gap⟩, test408⟩
theorem test420 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def yes420 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,minus⟩, test420⟩
end Moments.Fifth

end

section
namespace Moments.Fifth
open Arc
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000
theorem test1 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,minus,minus⟩,gap⟩ = true := by decide +kernel
def yes1 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,minus,minus⟩,gap⟩, test1⟩
theorem test13 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes13 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,plus,gap⟩,gap⟩, test13⟩
theorem test25 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨false,gap,plus⟩,gap⟩ = true := by decide +kernel
def yes25 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨false,gap,plus⟩,gap⟩, test25⟩
theorem test37 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,gap⟩,plus⟩ = true := by decide +kernel
def yes37 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,gap⟩,plus⟩, test37⟩
theorem test49 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def yes49 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,plus,gap⟩,plus⟩, test49⟩
theorem test61 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes61 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,gap,gap⟩,gap⟩, test61⟩
theorem test73 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,plus⟩,gap⟩ = true := by decide +kernel
def yes73 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,plus⟩,gap⟩, test73⟩
theorem test85 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def yes85 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,plus,gap⟩,plus⟩, test85⟩
theorem test97 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def yes97 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,minus⟩,minus⟩, test97⟩
theorem test109 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,plus,plus⟩,minus⟩ = true := by decide +kernel
def yes109 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,plus,plus⟩,minus⟩, test109⟩
theorem test121 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes121 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,gap,gap⟩,gap⟩, test121⟩
theorem test133 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes133 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,gap,gap⟩,gap⟩, test133⟩
theorem test145 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def yes145 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,gap⟩, test145⟩
theorem test157 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,minus,gap⟩,gap⟩ = true := by decide +kernel
def yes157 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,minus,gap⟩,gap⟩, test157⟩
theorem test169 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def yes169 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,plus⟩, test169⟩
theorem test181 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,plus⟩,minus⟩ = true := by decide +kernel
def yes181 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,plus⟩,minus⟩, test181⟩
theorem test193 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def yes193 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,gap,plus⟩,gap⟩, test193⟩
theorem test205 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def yes205 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,minus⟩, test205⟩
theorem test217 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def yes217 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,gap⟩, test217⟩
theorem test229 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,gap⟩ = true := by decide +kernel
def yes229 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,gap⟩, test229⟩
theorem test241 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,minus,gap⟩,gap⟩ = true := by decide +kernel
def yes241 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,minus,gap⟩,gap⟩, test241⟩
theorem test253 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,plus,minus⟩,gap⟩ = true := by decide +kernel
def yes253 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,plus,minus⟩,gap⟩, test253⟩
theorem test265 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def yes265 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,gap,plus⟩,gap⟩, test265⟩
theorem test277 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,minus⟩ = true := by decide +kernel
def yes277 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,minus⟩, test277⟩
theorem test289 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,minus⟩ = true := by decide +kernel
def yes289 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,minus⟩, test289⟩
theorem test301 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def yes301 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,plus⟩, test301⟩
theorem test313 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes313 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,plus,gap⟩,gap⟩, test313⟩
theorem test325 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def yes325 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,plus⟩, test325⟩
theorem test337 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def yes337 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,gap⟩, test337⟩
theorem test349 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,minus⟩ = true := by decide +kernel
def yes349 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,minus⟩, test349⟩
theorem test361 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,minus⟩,plus⟩ = true := by decide +kernel
def yes361 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,minus⟩,plus⟩, test361⟩
theorem test373 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def yes373 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,plus⟩, test373⟩
theorem test385 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def yes385 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,plus⟩, test385⟩
theorem test397 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,gap⟩ = true := by decide +kernel
def yes397 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,gap⟩, test397⟩
theorem test409 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def yes409 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,minus⟩, test409⟩
theorem test421 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def yes421 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,minus⟩, test421⟩
end Moments.Fifth

end

section
namespace Moments.Fifth
open Arc
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000
theorem test2 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,minus,gap⟩,minus⟩ = true := by decide +kernel
def yes2 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,minus,gap⟩,minus⟩, test2⟩
theorem test14 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,minus,gap⟩,gap⟩ = true := by decide +kernel
def yes14 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,minus,gap⟩,gap⟩, test14⟩
theorem test26 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨false,plus,gap⟩,minus⟩ = true := by decide +kernel
def yes26 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨false,plus,gap⟩,minus⟩, test26⟩
theorem test38 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,plus⟩,gap⟩ = true := by decide +kernel
def yes38 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,plus⟩,gap⟩, test38⟩
theorem test50 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def yes50 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,plus,plus⟩,gap⟩, test50⟩
theorem test62 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def yes62 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,gap,gap⟩,plus⟩, test62⟩
theorem test74 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,plus⟩,plus⟩ = true := by decide +kernel
def yes74 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,plus⟩,plus⟩, test74⟩
theorem test86 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def yes86 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,plus,plus⟩,gap⟩, test86⟩
theorem test98 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def yes98 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,minus⟩,gap⟩, test98⟩
theorem test110 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def yes110 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,plus,plus⟩,gap⟩, test110⟩
theorem test122 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def yes122 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,gap,gap⟩,plus⟩, test122⟩
theorem test134 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def yes134 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,gap,gap⟩,plus⟩, test134⟩
theorem test146 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,plus⟩ = true := by decide +kernel
def yes146 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,plus⟩, test146⟩
theorem test158 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,minus,plus⟩,minus⟩ = true := by decide +kernel
def yes158 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,minus,plus⟩,minus⟩, test158⟩
theorem test170 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes170 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,plus,gap⟩,gap⟩, test170⟩
theorem test182 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def yes182 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,plus⟩,gap⟩, test182⟩
theorem test194 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def yes194 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,gap,plus⟩,plus⟩, test194⟩
theorem test206 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes206 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,gap⟩, test206⟩
theorem test218 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def yes218 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,plus⟩, test218⟩
theorem test230 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,plus⟩ = true := by decide +kernel
def yes230 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,plus⟩, test230⟩
theorem test242 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,minus,plus⟩,minus⟩ = true := by decide +kernel
def yes242 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,minus,plus⟩,minus⟩, test242⟩
theorem test254 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,plus,minus⟩,plus⟩ = true := by decide +kernel
def yes254 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,plus,minus⟩,plus⟩, test254⟩
theorem test266 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def yes266 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,gap,plus⟩,plus⟩, test266⟩
theorem test278 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def yes278 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,gap⟩, test278⟩
theorem test290 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,gap⟩ = true := by decide +kernel
def yes290 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,gap⟩, test290⟩
theorem test302 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes302 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,plus,gap⟩,gap⟩, test302⟩
theorem test314 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def yes314 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,plus,gap⟩,plus⟩, test314⟩
theorem test326 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def yes326 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,plus,plus⟩,gap⟩, test326⟩
theorem test338 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def yes338 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,plus⟩, test338⟩
theorem test350 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def yes350 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,gap⟩, test350⟩
theorem test362 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def yes362 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,minus⟩, test362⟩
theorem test374 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,plus,minus⟩,⟨true,plus,minus⟩,minus⟩ = true := by decide +kernel
def yes374 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,plus,minus⟩,⟨true,plus,minus⟩,minus⟩, test374⟩
theorem test386 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,minus⟩ = true := by decide +kernel
def yes386 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,minus⟩, test386⟩
theorem test398 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,plus⟩ = true := by decide +kernel
def yes398 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,plus⟩, test398⟩
theorem test410 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def yes410 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,gap⟩, test410⟩
theorem test422 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes422 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,gap⟩, test422⟩
end Moments.Fifth

end

section
namespace Moments.Fifth
open Arc
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000
theorem test3 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,minus,gap⟩,gap⟩ = true := by decide +kernel
def yes3 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,minus,gap⟩,gap⟩, test3⟩
theorem test15 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,gap,minus⟩,minus⟩ = true := by decide +kernel
def yes15 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,gap,minus⟩,minus⟩, test15⟩
theorem test27 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨false,gap,gap⟩,minus⟩ = true := by decide +kernel
def yes27 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨false,gap,gap⟩,minus⟩, test27⟩
theorem test39 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,plus⟩,plus⟩ = true := by decide +kernel
def yes39 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,plus⟩,plus⟩, test39⟩
theorem test51 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def yes51 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,plus,plus⟩,plus⟩, test51⟩
theorem test63 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def yes63 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,gap,plus⟩,plus⟩, test63⟩
theorem test75 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def yes75 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,minus⟩,minus⟩, test75⟩
theorem test87 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def yes87 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,plus,plus⟩,plus⟩, test87⟩
theorem test99 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,minus⟩,plus⟩ = true := by decide +kernel
def yes99 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,minus⟩,plus⟩, test99⟩
theorem test111 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def yes111 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,plus,plus⟩,plus⟩, test111⟩
theorem test123 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def yes123 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,gap,plus⟩,gap⟩, test123⟩
theorem test135 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def yes135 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,gap,plus⟩,plus⟩, test135⟩
theorem test147 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def yes147 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,minus⟩, test147⟩
theorem test159 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,minus,plus⟩,gap⟩ = true := by decide +kernel
def yes159 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,minus,plus⟩,gap⟩, test159⟩
theorem test171 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def yes171 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,plus,gap⟩,plus⟩, test171⟩
theorem test183 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def yes183 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,plus⟩,plus⟩, test183⟩
theorem test195 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def yes195 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,minus⟩, test195⟩
theorem test207 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def yes207 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,plus⟩, test207⟩
theorem test219 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,plus,gap⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def yes219 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,plus,gap⟩,⟨true,plus,gap⟩,minus⟩, test219⟩
theorem test231 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,minus,plus⟩,gap⟩ = true := by decide +kernel
def yes231 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,minus,plus⟩,gap⟩, test231⟩
theorem test243 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,minus,plus⟩,gap⟩ = true := by decide +kernel
def yes243 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,minus,plus⟩,gap⟩, test243⟩
theorem test255 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes255 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,plus,gap⟩,gap⟩, test255⟩
theorem test267 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,plus,minus⟩,gap⟩ = true := by decide +kernel
def yes267 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,plus,minus⟩,gap⟩, test267⟩
theorem test279 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def yes279 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,plus⟩, test279⟩
theorem test291 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,minus⟩ = true := by decide +kernel
def yes291 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,minus⟩, test291⟩
theorem test303 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def yes303 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,plus,gap⟩,plus⟩, test303⟩
theorem test315 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def yes315 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,plus,plus⟩,plus⟩, test315⟩
theorem test327 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def yes327 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,plus,plus⟩,plus⟩, test327⟩
theorem test339 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,gap,plus⟩,minus⟩ = true := by decide +kernel
def yes339 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,gap,plus⟩,minus⟩, test339⟩
theorem test351 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def yes351 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,plus⟩, test351⟩
theorem test363 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes363 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,gap⟩, test363⟩
theorem test375 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,plus,minus⟩,⟨true,plus,minus⟩,gap⟩ = true := by decide +kernel
def yes375 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,plus,minus⟩,⟨true,plus,minus⟩,gap⟩, test375⟩
theorem test387 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def yes387 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,gap⟩, test387⟩
theorem test399 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def yes399 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,minus⟩, test399⟩
theorem test411 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,plus⟩ = true := by decide +kernel
def yes411 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,plus⟩, test411⟩
theorem test423 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def yes423 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,gap⟩, test423⟩
end Moments.Fifth

end

section
namespace Moments.Fifth
open Arc
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000
theorem test4 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,minus,gap⟩,plus⟩ = true := by decide +kernel
def yes4 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,minus,gap⟩,plus⟩, test4⟩
theorem test16 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,gap,minus⟩,gap⟩ = true := by decide +kernel
def yes16 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,gap,minus⟩,gap⟩, test16⟩
theorem test28 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨false,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes28 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨false,gap,gap⟩,gap⟩, test28⟩
theorem test40 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def yes40 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,minus⟩,minus⟩, test40⟩
theorem test52 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,minus,minus⟩,minus⟩ = true := by decide +kernel
def yes52 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,minus,minus⟩,minus⟩, test52⟩
theorem test64 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes64 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,plus,gap⟩,gap⟩, test64⟩
theorem test76 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def yes76 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,minus⟩,gap⟩, test76⟩
theorem test88 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,minus⟩,minus⟩ = true := by decide +kernel
def yes88 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,minus⟩,minus⟩, test88⟩
theorem test100 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def yes100 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,gap⟩,minus⟩, test100⟩
theorem test112 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,minus⟩,minus⟩ = true := by decide +kernel
def yes112 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,minus⟩,minus⟩, test112⟩
theorem test124 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def yes124 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,gap,plus⟩,plus⟩, test124⟩
theorem test136 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def yes136 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,plus,plus⟩,plus⟩, test136⟩
theorem test148 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes148 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,gap⟩, test148⟩
theorem test160 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,minus,plus⟩,plus⟩ = true := by decide +kernel
def yes160 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,minus,plus⟩,plus⟩, test160⟩
theorem test172 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def yes172 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,plus,plus⟩,gap⟩, test172⟩
theorem test184 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes184 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,plus,gap⟩,gap⟩, test184⟩
theorem test196 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes196 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,gap⟩, test196⟩
theorem test208 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,minus⟩ = true := by decide +kernel
def yes208 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,minus⟩, test208⟩
theorem test220 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,plus,gap⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes220 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,plus,gap⟩,⟨true,plus,gap⟩,gap⟩, test220⟩
theorem test232 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,minus,plus⟩,plus⟩ = true := by decide +kernel
def yes232 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,minus,plus⟩,plus⟩, test232⟩
theorem test244 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,minus,plus⟩,plus⟩ = true := by decide +kernel
def yes244 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,minus,plus⟩,plus⟩, test244⟩
theorem test256 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def yes256 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,plus,gap⟩,plus⟩, test256⟩
theorem test268 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes268 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,plus,gap⟩,gap⟩, test268⟩
theorem test280 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,gap,plus⟩,⟨true,gap,plus⟩,minus⟩ = true := by decide +kernel
def yes280 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,plus⟩,⟨true,gap,plus⟩,minus⟩, test280⟩
theorem test292 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,gap⟩ = true := by decide +kernel
def yes292 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,gap⟩, test292⟩
theorem test304 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def yes304 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,plus,plus⟩,gap⟩, test304⟩
theorem test316 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def yes316 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,minus⟩,minus⟩, test316⟩
theorem test328 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def yes328 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,minus⟩, test328⟩
theorem test340 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def yes340 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,gap,plus⟩,gap⟩, test340⟩
theorem test352 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,minus⟩ = true := by decide +kernel
def yes352 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,minus⟩, test352⟩
theorem test364 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def yes364 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,plus⟩, test364⟩
theorem test376 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,plus,minus⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def yes376 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,plus,minus⟩,⟨true,plus,gap⟩,minus⟩, test376⟩
theorem test388 : checkAt (extraScore lp) ⟨⟨false,true,plus⟩,⟨true,plus,minus⟩,⟨true,plus,minus⟩,minus⟩ = true := by decide +kernel
def yes388 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,plus⟩,⟨true,plus,minus⟩,⟨true,plus,minus⟩,minus⟩, test388⟩
theorem test400 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def yes400 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,gap⟩, test400⟩
theorem test412 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes412 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,gap⟩, test412⟩
theorem test424 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,gap,plus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def yes424 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,gap,plus⟩,⟨true,gap,plus⟩,gap⟩, test424⟩
end Moments.Fifth

end

section
namespace Moments.Fifth
open Arc
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000
theorem test5 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,minus⟩,minus⟩ = true := by decide +kernel
def yes5 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,minus⟩,minus⟩, test5⟩
theorem test17 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,gap,minus⟩,plus⟩ = true := by decide +kernel
def yes17 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,gap,minus⟩,plus⟩, test17⟩
theorem test29 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨false,gap,plus⟩,gap⟩ = true := by decide +kernel
def yes29 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨false,gap,plus⟩,gap⟩, test29⟩
theorem test41 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def yes41 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,minus⟩,gap⟩, test41⟩
theorem test53 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,minus,minus⟩,gap⟩ = true := by decide +kernel
def yes53 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,minus,minus⟩,gap⟩, test53⟩
theorem test65 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def yes65 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,plus,gap⟩,plus⟩, test65⟩
theorem test77 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,minus⟩,plus⟩ = true := by decide +kernel
def yes77 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,minus⟩,plus⟩, test77⟩
theorem test89 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,minus⟩,gap⟩ = true := by decide +kernel
def yes89 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,minus⟩,gap⟩, test89⟩
theorem test101 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes101 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,gap⟩,gap⟩, test101⟩
theorem test113 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,minus⟩,gap⟩ = true := by decide +kernel
def yes113 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,minus⟩,gap⟩, test113⟩
theorem test125 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def yes125 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,plus,gap⟩,plus⟩, test125⟩
theorem test137 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,minus⟩ = true := by decide +kernel
def yes137 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,minus⟩, test137⟩
theorem test149 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def yes149 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,plus⟩, test149⟩
theorem test161 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def yes161 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,minus⟩, test161⟩
theorem test173 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def yes173 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,plus,plus⟩,plus⟩, test173⟩
theorem test185 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def yes185 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,plus,gap⟩,plus⟩, test185⟩
theorem test197 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def yes197 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,plus⟩, test197⟩
theorem test209 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def yes209 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,gap⟩, test209⟩
theorem test221 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,minus⟩ = true := by decide +kernel
def yes221 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,minus⟩, test221⟩
theorem test233 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def yes233 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,minus⟩, test233⟩
theorem test245 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def yes245 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,minus⟩, test245⟩
theorem test257 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def yes257 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,plus,plus⟩,gap⟩, test257⟩
theorem test269 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def yes269 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,plus,gap⟩,plus⟩, test269⟩
theorem test281 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,gap,plus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def yes281 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,plus⟩,⟨true,gap,plus⟩,gap⟩, test281⟩
theorem test293 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,plus⟩ = true := by decide +kernel
def yes293 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,plus⟩, test293⟩
theorem test305 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def yes305 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,plus,plus⟩,plus⟩, test305⟩
theorem test317 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def yes317 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,minus⟩,gap⟩, test317⟩
theorem test329 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes329 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,gap⟩, test329⟩
theorem test341 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def yes341 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,minus⟩, test341⟩
theorem test353 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def yes353 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,gap⟩, test353⟩
theorem test365 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def yes365 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,plus⟩,gap⟩, test365⟩
theorem test377 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,plus,minus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes377 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,plus,minus⟩,⟨true,plus,gap⟩,gap⟩, test377⟩
theorem test389 : checkAt (extraScore lp) ⟨⟨false,true,plus⟩,⟨true,plus,minus⟩,⟨true,plus,minus⟩,gap⟩ = true := by decide +kernel
def yes389 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,plus⟩,⟨true,plus,minus⟩,⟨true,plus,minus⟩,gap⟩, test389⟩
theorem test401 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,plus⟩ = true := by decide +kernel
def yes401 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,plus⟩, test401⟩
theorem test413 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def yes413 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,plus⟩, test413⟩
theorem test425 : checkAt (extraScore lp) ⟨⟨true,true,gap⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes425 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,gap⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,gap⟩, test425⟩
end Moments.Fifth

end

section
namespace Moments.Fifth
open Arc
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000
theorem test6 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,minus⟩,gap⟩ = true := by decide +kernel
def yes6 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,minus⟩,gap⟩, test6⟩
theorem test18 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes18 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,gap,gap⟩,gap⟩, test18⟩
theorem test30 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨false,gap,plus⟩,gap⟩ = true := by decide +kernel
def yes30 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨false,gap,plus⟩,gap⟩, test30⟩
theorem test42 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,minus⟩,plus⟩ = true := by decide +kernel
def yes42 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,minus⟩,plus⟩, test42⟩
theorem test54 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,minus,minus⟩,plus⟩ = true := by decide +kernel
def yes54 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,minus,minus⟩,plus⟩, test54⟩
theorem test66 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def yes66 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,plus,plus⟩,plus⟩, test66⟩
theorem test78 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def yes78 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,gap⟩,minus⟩, test78⟩
theorem test90 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,minus⟩,plus⟩ = true := by decide +kernel
def yes90 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,minus⟩,plus⟩, test90⟩
theorem test102 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def yes102 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,gap⟩,plus⟩, test102⟩
theorem test114 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,gap⟩,minus⟩ = true := by decide +kernel
def yes114 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,gap⟩,minus⟩, test114⟩
theorem test126 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def yes126 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,plus,plus⟩,plus⟩, test126⟩
theorem test138 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,gap⟩ = true := by decide +kernel
def yes138 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,gap⟩, test138⟩
theorem test150 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def yes150 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,gap⟩, test150⟩
theorem test162 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def yes162 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,gap⟩, test162⟩
theorem test174 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,minus,plus⟩,minus⟩ = true := by decide +kernel
def yes174 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,minus,plus⟩,minus⟩, test174⟩
theorem test186 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def yes186 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,plus,plus⟩,gap⟩, test186⟩
theorem test198 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def yes198 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,plus,plus⟩,gap⟩, test198⟩
theorem test210 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def yes210 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,plus,plus⟩,plus⟩, test210⟩
theorem test222 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def yes222 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,gap⟩, test222⟩
theorem test234 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes234 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,gap⟩, test234⟩
theorem test246 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def yes246 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,gap⟩, test246⟩
theorem test258 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def yes258 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,plus,plus⟩,plus⟩, test258⟩
theorem test270 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def yes270 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,plus,plus⟩,gap⟩, test270⟩
theorem test282 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def yes282 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,minus⟩, test282⟩
theorem test294 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def yes294 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,minus⟩, test294⟩
theorem test306 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,minus,gap⟩,gap⟩ = true := by decide +kernel
def yes306 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,minus,gap⟩,gap⟩, test306⟩
theorem test318 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def yes318 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,minus⟩, test318⟩
theorem test330 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,minus⟩ = true := by decide +kernel
def yes330 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,minus⟩, test330⟩
theorem test342 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes342 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,gap⟩, test342⟩
theorem test354 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def yes354 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,gap,minus⟩,minus⟩, test354⟩
theorem test366 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def yes366 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,plus⟩,plus⟩, test366⟩
theorem test378 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,plus,minus⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def yes378 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,plus,minus⟩,⟨true,plus,gap⟩,plus⟩, test378⟩
theorem test390 : checkAt (extraScore lp) ⟨⟨false,true,plus⟩,⟨true,plus,minus⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def yes390 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,plus⟩,⟨true,plus,minus⟩,⟨true,plus,gap⟩,minus⟩, test390⟩
theorem test402 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def yes402 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,minus⟩, test402⟩
theorem test414 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def yes414 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,plus⟩, test414⟩
end Moments.Fifth

end

section
namespace Moments.Fifth
open Arc
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000
theorem test7 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,minus⟩,plus⟩ = true := by decide +kernel
def yes7 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,minus⟩,plus⟩, test7⟩
theorem test19 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,gap,gap⟩,plus⟩ = true := by decide +kernel
def yes19 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,gap,gap⟩,plus⟩, test19⟩
theorem test31 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨false,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes31 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨false,gap,gap⟩,gap⟩, test31⟩
theorem test43 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def yes43 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,gap⟩,minus⟩, test43⟩
theorem test55 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,minus,gap⟩,gap⟩ = true := by decide +kernel
def yes55 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,minus,gap⟩,gap⟩, test55⟩
theorem test67 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,minus⟩,minus⟩ = true := by decide +kernel
def yes67 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,minus⟩,minus⟩, test67⟩
theorem test79 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes79 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,gap⟩,gap⟩, test79⟩
theorem test91 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,gap⟩,minus⟩ = true := by decide +kernel
def yes91 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,gap⟩,minus⟩, test91⟩
theorem test103 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,plus⟩,minus⟩ = true := by decide +kernel
def yes103 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,plus⟩,minus⟩, test103⟩
theorem test115 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,gap⟩,gap⟩ = true := by decide +kernel
def yes115 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,gap⟩,gap⟩, test115⟩
theorem test127 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,minus,minus⟩,minus⟩ = true := by decide +kernel
def yes127 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,minus,minus⟩,minus⟩, test127⟩
theorem test139 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,minus⟩ = true := by decide +kernel
def yes139 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,minus⟩, test139⟩
theorem test151 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def yes151 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,plus⟩, test151⟩
theorem test163 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,plus⟩ = true := by decide +kernel
def yes163 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,plus⟩, test163⟩
theorem test175 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,minus,plus⟩,gap⟩ = true := by decide +kernel
def yes175 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,minus,plus⟩,gap⟩, test175⟩
theorem test187 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def yes187 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,plus,plus⟩,plus⟩, test187⟩
theorem test199 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def yes199 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,plus,plus⟩,plus⟩, test199⟩
theorem test211 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,gap,plus⟩,minus⟩ = true := by decide +kernel
def yes211 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,gap,plus⟩,minus⟩, test211⟩
theorem test223 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def yes223 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,plus⟩, test223⟩
theorem test235 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def yes235 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,plus⟩, test235⟩
theorem test247 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def yes247 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,minus⟩, test247⟩
theorem test259 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,minus,plus⟩,minus⟩ = true := by decide +kernel
def yes259 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,minus,plus⟩,minus⟩, test259⟩
theorem test271 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def yes271 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,plus,plus⟩,plus⟩, test271⟩
theorem test283 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes283 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,gap⟩, test283⟩
theorem test295 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def yes295 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,gap⟩, test295⟩
theorem test307 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def yes307 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,minus⟩, test307⟩
theorem test319 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes319 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,gap⟩, test319⟩
theorem test331 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def yes331 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,gap⟩, test331⟩
theorem test343 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def yes343 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,plus⟩, test343⟩
theorem test355 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def yes355 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,gap,minus⟩,gap⟩, test355⟩
theorem test367 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes367 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,gap⟩, test367⟩
theorem test379 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,plus,minus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def yes379 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,plus,minus⟩,⟨true,plus,plus⟩,gap⟩, test379⟩
theorem test391 : checkAt (extraScore lp) ⟨⟨false,true,plus⟩,⟨true,plus,minus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes391 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,plus⟩,⟨true,plus,minus⟩,⟨true,plus,gap⟩,gap⟩, test391⟩
theorem test403 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes403 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,gap⟩, test403⟩
theorem test415 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes415 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,gap⟩,⟨true,plus,gap⟩,gap⟩, test415⟩
end Moments.Fifth

end

section
namespace Moments.Fifth
open Arc
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000
theorem test8 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,gap⟩,minus⟩ = true := by decide +kernel
def yes8 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,gap⟩,minus⟩, test8⟩
theorem test20 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,gap,plus⟩,plus⟩ = true := by decide +kernel
def yes20 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,gap,plus⟩,plus⟩, test20⟩
theorem test32 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,minus⟩,minus⟩ = true := by decide +kernel
def yes32 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,minus⟩,minus⟩, test32⟩
theorem test44 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes44 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,gap⟩,gap⟩, test44⟩
theorem test56 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,minus,gap⟩,plus⟩ = true := by decide +kernel
def yes56 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,minus,gap⟩,plus⟩, test56⟩
theorem test68 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,minus⟩,gap⟩ = true := by decide +kernel
def yes68 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,minus⟩,gap⟩, test68⟩
theorem test80 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def yes80 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,gap⟩,plus⟩, test80⟩
theorem test92 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,gap⟩,gap⟩ = true := by decide +kernel
def yes92 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,gap⟩,gap⟩, test92⟩
theorem test104 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def yes104 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,plus⟩,gap⟩, test104⟩
theorem test116 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,gap⟩,plus⟩ = true := by decide +kernel
def yes116 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,gap⟩,plus⟩, test116⟩
theorem test128 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,minus,minus⟩,gap⟩ = true := by decide +kernel
def yes128 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,minus,minus⟩,gap⟩, test128⟩
theorem test140 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,gap⟩ = true := by decide +kernel
def yes140 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,gap⟩, test140⟩
theorem test152 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes152 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,plus,gap⟩,gap⟩, test152⟩
theorem test164 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def yes164 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,minus⟩, test164⟩
theorem test176 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def yes176 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,minus⟩,minus⟩, test176⟩
theorem test188 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def yes188 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,gap,minus⟩,minus⟩, test188⟩
theorem test200 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def yes200 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,minus⟩, test200⟩
theorem test212 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def yes212 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,gap,plus⟩,gap⟩, test212⟩
theorem test224 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,minus⟩ = true := by decide +kernel
def yes224 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,minus⟩, test224⟩
theorem test236 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def yes236 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,gap⟩, test236⟩
theorem test248 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes248 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,gap⟩, test248⟩
theorem test260 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,minus,plus⟩,gap⟩ = true := by decide +kernel
def yes260 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,minus,plus⟩,gap⟩, test260⟩
theorem test272 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def yes272 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,minus⟩, test272⟩
theorem test284 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,minus⟩ = true := by decide +kernel
def yes284 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,minus⟩, test284⟩
theorem test296 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,plus⟩ = true := by decide +kernel
def yes296 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,minus⟩,plus⟩, test296⟩
theorem test308 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def yes308 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,gap⟩, test308⟩
theorem test320 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def yes320 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,plus⟩, test320⟩
theorem test332 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def yes332 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,plus⟩, test332⟩
theorem test344 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,minus⟩ = true := by decide +kernel
def yes344 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,minus⟩, test344⟩
theorem test356 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def yes356 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,minus⟩, test356⟩
theorem test368 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,gap,gap⟩,⟨true,plus,minus⟩,minus⟩ = true := by decide +kernel
def yes368 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,gap⟩,⟨true,plus,minus⟩,minus⟩, test368⟩
theorem test380 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,plus,minus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def yes380 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,plus,minus⟩,⟨true,plus,plus⟩,plus⟩, test380⟩
theorem test392 : checkAt (extraScore lp) ⟨⟨false,true,plus⟩,⟨true,plus,minus⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def yes392 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,plus⟩,⟨true,plus,minus⟩,⟨true,plus,gap⟩,plus⟩, test392⟩
theorem test404 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def yes404 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,plus⟩, test404⟩
theorem test416 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def yes416 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,minus⟩, test416⟩
end Moments.Fifth

end

section
namespace Moments.Fifth
open Arc
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000
theorem test9 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes9 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,gap⟩,gap⟩, test9⟩
theorem test21 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes21 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨false,plus,gap⟩,gap⟩, test21⟩
theorem test33 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,minus⟩,gap⟩ = true := by decide +kernel
def yes33 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,minus⟩,gap⟩, test33⟩
theorem test45 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def yes45 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,gap⟩,plus⟩, test45⟩
theorem test57 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,minus,plus⟩,plus⟩ = true := by decide +kernel
def yes57 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,minus,plus⟩,plus⟩, test57⟩
theorem test69 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,minus⟩,plus⟩ = true := by decide +kernel
def yes69 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,minus⟩,plus⟩, test69⟩
theorem test81 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def yes81 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,plus⟩,gap⟩, test81⟩
theorem test93 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,gap⟩,plus⟩ = true := by decide +kernel
def yes93 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,gap⟩,plus⟩, test93⟩
theorem test105 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def yes105 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,gap,plus⟩,plus⟩, test105⟩
theorem test117 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,plus⟩,minus⟩ = true := by decide +kernel
def yes117 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,plus⟩,minus⟩, test117⟩
theorem test129 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,minus,minus⟩,plus⟩ = true := by decide +kernel
def yes129 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,minus,minus⟩,plus⟩, test129⟩
theorem test141 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,plus⟩ = true := by decide +kernel
def yes141 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,minus,gap⟩,plus⟩, test141⟩
theorem test153 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def yes153 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,plus,gap⟩,plus⟩, test153⟩
theorem test165 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes165 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,gap⟩, test165⟩
theorem test177 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def yes177 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,minus⟩,gap⟩, test177⟩
theorem test189 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def yes189 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,gap,minus⟩,gap⟩, test189⟩
theorem test201 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes201 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,gap⟩, test201⟩
theorem test213 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def yes213 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,minus⟩, test213⟩
theorem test225 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def yes225 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,gap⟩, test225⟩
theorem test237 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def yes237 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,plus⟩, test237⟩
theorem test249 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def yes249 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,plus⟩, test249⟩
theorem test261 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def yes261 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,gap,gap⟩,minus⟩, test261⟩
theorem test273 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes273 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,gap,gap⟩,gap⟩, test273⟩
theorem test285 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def yes285 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,gap⟩, test285⟩
theorem test297 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def yes297 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,minus⟩, test297⟩
theorem test309 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,plus⟩ = true := by decide +kernel
def yes309 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,minus⟩,plus⟩, test309⟩
theorem test321 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def yes321 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,plus⟩,gap⟩, test321⟩
theorem test333 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def yes333 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,minus⟩, test333⟩
theorem test345 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def yes345 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,gap⟩, test345⟩
theorem test357 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes357 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,gap⟩, test357⟩
theorem test369 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,gap,gap⟩,⟨true,plus,minus⟩,gap⟩ = true := by decide +kernel
def yes369 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,gap⟩,⟨true,plus,minus⟩,gap⟩, test369⟩
theorem test381 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,plus,gap⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def yes381 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,plus,gap⟩,⟨true,plus,gap⟩,minus⟩, test381⟩
theorem test393 : checkAt (extraScore lp) ⟨⟨false,true,plus⟩,⟨true,plus,gap⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes393 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,plus⟩,⟨true,plus,gap⟩,⟨true,plus,gap⟩,gap⟩, test393⟩
theorem test405 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def yes405 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,gap⟩, test405⟩
theorem test417 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes417 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,gap⟩, test417⟩
end Moments.Fifth

end

section
namespace Moments.Fifth
open Arc
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000
theorem test10 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,gap⟩,plus⟩ = true := by decide +kernel
def yes10 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,gap⟩,plus⟩, test10⟩
theorem test22 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨false,gap,gap⟩,minus⟩ = true := by decide +kernel
def yes22 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨false,gap,gap⟩,minus⟩, test22⟩
theorem test34 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,minus⟩,plus⟩ = true := by decide +kernel
def yes34 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,minus⟩,plus⟩, test34⟩
theorem test46 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def yes46 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,plus⟩,gap⟩, test46⟩
theorem test58 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,gap,minus⟩,minus⟩ = true := by decide +kernel
def yes58 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,gap,minus⟩,minus⟩, test58⟩
theorem test70 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,gap⟩,minus⟩ = true := by decide +kernel
def yes70 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,gap⟩,minus⟩, test70⟩
theorem test82 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def yes82 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,gap,plus⟩,plus⟩, test82⟩
theorem test94 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,plus⟩,minus⟩ = true := by decide +kernel
def yes94 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,plus⟩,minus⟩, test94⟩
theorem test106 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def yes106 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,plus,gap⟩,minus⟩, test106⟩
theorem test118 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,plus⟩,gap⟩ = true := by decide +kernel
def yes118 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,plus⟩,gap⟩, test118⟩
theorem test130 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,minus,gap⟩,gap⟩ = true := by decide +kernel
def yes130 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,minus,gap⟩,gap⟩, test130⟩
theorem test142 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,minus,plus⟩,gap⟩ = true := by decide +kernel
def yes142 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,minus,plus⟩,gap⟩, test142⟩
theorem test154 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def yes154 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,plus,plus⟩,gap⟩, test154⟩
theorem test166 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def yes166 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,plus⟩, test166⟩
theorem test178 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def yes178 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,gap⟩,minus⟩, test178⟩
theorem test190 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,minus⟩ = true := by decide +kernel
def yes190 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,minus⟩, test190⟩
theorem test202 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,minus⟩ = true := by decide +kernel
def yes202 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,minus⟩, test202⟩
theorem test214 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes214 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,gap⟩, test214⟩
theorem test226 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,minus⟩ = true := by decide +kernel
def yes226 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,minus⟩, test226⟩
theorem test238 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,plus,plus⟩,gap⟩ = true := by decide +kernel
def yes238 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,plus,plus⟩,gap⟩, test238⟩
theorem test250 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,minus⟩ = true := by decide +kernel
def yes250 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,minus⟩, test250⟩
theorem test262 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes262 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,gap,gap⟩,gap⟩, test262⟩
theorem test274 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,minus⟩ = true := by decide +kernel
def yes274 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,minus⟩, test274⟩
theorem test286 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def yes286 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,plus⟩, test286⟩
theorem test298 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes298 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,gap⟩, test298⟩
theorem test310 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes310 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,gap⟩, test310⟩
theorem test322 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def yes322 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,plus⟩,plus⟩, test322⟩
theorem test334 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes334 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,gap⟩, test334⟩
theorem test346 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def yes346 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,plus⟩,⟨true,plus,plus⟩,plus⟩, test346⟩
theorem test358 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def yes358 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,plus⟩, test358⟩
theorem test370 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,gap,gap⟩,⟨true,plus,minus⟩,plus⟩ = true := by decide +kernel
def yes370 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,gap⟩,⟨true,plus,minus⟩,plus⟩, test370⟩
theorem test382 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,plus,gap⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes382 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,plus,gap⟩,⟨true,plus,gap⟩,gap⟩, test382⟩
theorem test394 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,minus⟩ = true := by decide +kernel
def yes394 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,minus⟩, test394⟩
theorem test406 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def yes406 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,plus⟩,plus⟩, test406⟩
theorem test418 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def yes418 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,plus⟩, test418⟩
end Moments.Fifth

end

section
namespace Moments.Fifth
open Arc
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000
theorem test11 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,plus⟩,gap⟩ = true := by decide +kernel
def yes11 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨false,gap,plus⟩,gap⟩, test11⟩
theorem test23 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨false,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes23 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨false,gap,gap⟩,gap⟩, test23⟩
theorem test35 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,gap⟩,minus⟩ = true := by decide +kernel
def yes35 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,minus,gap⟩,minus⟩, test35⟩
theorem test47 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,plus⟩,plus⟩ = true := by decide +kernel
def yes47 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,minus⟩,⟨true,gap,plus⟩,plus⟩, test47⟩
theorem test59 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,gap,minus⟩,gap⟩ = true := by decide +kernel
def yes59 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,minus,gap⟩,⟨true,gap,minus⟩,gap⟩, test59⟩
theorem test71 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,gap⟩,gap⟩ = true := by decide +kernel
def yes71 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,minus,gap⟩,gap⟩, test71⟩
theorem test83 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def yes83 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,minus⟩,⟨true,plus,gap⟩,minus⟩, test83⟩
theorem test95 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,plus⟩,gap⟩ = true := by decide +kernel
def yes95 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,minus,plus⟩,gap⟩, test95⟩
theorem test107 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes107 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,gap⟩,⟨true,plus,gap⟩,gap⟩, test107⟩
theorem test119 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,plus⟩,plus⟩ = true := by decide +kernel
def yes119 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨false,gap,plus⟩,⟨true,minus,plus⟩,plus⟩, test119⟩
theorem test131 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,minus,gap⟩,plus⟩ = true := by decide +kernel
def yes131 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨false,gap,gap⟩,⟨true,minus,gap⟩,plus⟩, test131⟩
theorem test143 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,minus,plus⟩,plus⟩ = true := by decide +kernel
def yes143 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,minus,plus⟩,plus⟩, test143⟩
theorem test155 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def yes155 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,minus⟩,⟨true,plus,plus⟩,plus⟩, test155⟩
theorem test167 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,minus⟩ = true := by decide +kernel
def yes167 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,minus⟩, test167⟩
theorem test179 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes179 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,minus,plus⟩,⟨true,gap,gap⟩,gap⟩, test179⟩
theorem test191 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,gap⟩ = true := by decide +kernel
def yes191 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,minus⟩,⟨true,gap,gap⟩,gap⟩, test191⟩
theorem test203 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def yes203 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,gap⟩, test203⟩
theorem test215 : checkAt (extraScore lp) ⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def yes215 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,minus⟩,⟨true,gap,plus⟩,⟨true,plus,gap⟩,plus⟩, test215⟩
theorem test227 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,gap⟩ = true := by decide +kernel
def yes227 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,gap⟩, test227⟩
theorem test239 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,plus,plus⟩,plus⟩ = true := by decide +kernel
def yes239 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,minus⟩,⟨true,plus,plus⟩,plus⟩, test239⟩
theorem test251 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def yes251 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,gap⟩,⟨true,gap,plus⟩,gap⟩, test251⟩
theorem test263 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def yes263 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,minus,plus⟩,⟨true,gap,gap⟩,plus⟩, test263⟩
theorem test275 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def yes275 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,gap,gap⟩,⟨true,gap,plus⟩,gap⟩, test275⟩
theorem test287 : checkAt (extraScore lp) ⟨⟨false,false,gap⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,minus⟩ = true := by decide +kernel
def yes287 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,false,gap⟩,⟨true,plus,plus⟩,⟨true,plus,plus⟩,minus⟩, test287⟩
theorem test299 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def yes299 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,minus⟩,⟨true,gap,gap⟩,plus⟩, test299⟩
theorem test311 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,plus⟩ = true := by decide +kernel
def yes311 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,minus,gap⟩,⟨true,gap,gap⟩,plus⟩, test311⟩
theorem test323 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def yes323 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,minus⟩,⟨true,plus,gap⟩,minus⟩, test323⟩
theorem test335 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,plus⟩ = true := by decide +kernel
def yes335 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,plus⟩, test335⟩
theorem test347 : checkAt (extraScore lp) ⟨⟨false,true,minus⟩,⟨true,plus,gap⟩,⟨true,plus,gap⟩,minus⟩ = true := by decide +kernel
def yes347 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,minus⟩,⟨true,plus,gap⟩,⟨true,plus,gap⟩,minus⟩, test347⟩
theorem test359 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,minus⟩,minus⟩ = true := by decide +kernel
def yes359 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,minus⟩,⟨true,plus,minus⟩,minus⟩, test359⟩
theorem test371 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes371 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,gap,gap⟩,⟨true,plus,gap⟩,gap⟩, test371⟩
theorem test383 : checkAt (extraScore lp) ⟨⟨false,true,gap⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,minus⟩ = true := by decide +kernel
def yes383 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨false,true,gap⟩,⟨true,plus,gap⟩,⟨true,plus,plus⟩,minus⟩, test383⟩
theorem test395 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,gap⟩ = true := by decide +kernel
def yes395 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,minus,minus⟩,gap⟩, test395⟩
theorem test407 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,plus,gap⟩,gap⟩ = true := by decide +kernel
def yes407 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,minus,minus⟩,⟨true,plus,gap⟩,gap⟩, test407⟩
theorem test419 : checkAt (extraScore lp) ⟨⟨true,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,plus⟩,gap⟩ = true := by decide +kernel
def yes419 : Option (Ticket (extraScore lp)) := some ⟨⟨⟨true,true,minus⟩,⟨true,gap,minus⟩,⟨true,gap,plus⟩,gap⟩, test419⟩
end Moments.Fifth

end

/- 10. Coverage and the exclusion of a small minimum -/

section
namespace Moments.Fifth
open Arc
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000
abbrev Reply := Option (Ticket (extraScore lp))
def empty3 : Arc → Arc → Arc → Reply := fun _ _ _ => none
def empty6 : Arc → Arc → Arc → Arc → Arc → Arc → Reply := fun _ _ _ => empty3

def ticket0v0 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes31 (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket0v18 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes28 (none : Reply) yes27) (tabA yes29 (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket0v19 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA yes30 (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket0v20 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes23 yes24 yes22) (tabA yes25 (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) yes26) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket0v24 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes18 yes19 (none : Reply)) (tabA (none : Reply) yes20 (none : Reply)) (tabA yes16 yes17 yes15)) (tabA (tabA yes21 (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA yes14 (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket0v26 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes9 yes10 yes8) (tabA yes11 yes12 (none : Reply)) (tabA yes6 yes7 yes5)) (tabA (tabA yes13 (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA yes3 yes4 yes2) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA yes1 (none : Reply) yes0)))
def house0 : Arc → Arc → Arc → Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA ticket0v0 empty3 empty3) (tabA empty3 empty3 empty3) (tabA empty3 empty3 empty3)) (tabA (tabA empty3 empty3 empty3) (tabA empty3 empty3 empty3) (tabA empty3 empty3 empty3)) (tabA (tabA ticket0v18 ticket0v19 ticket0v20) (tabA empty3 empty3 empty3) (tabA ticket0v24 empty3 ticket0v26)))
def ticket1v0 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes133 yes134 (none : Reply)) (tabA (none : Reply) yes135 (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) yes136 (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA yes130 yes131 (none : Reply)) (tabA (none : Reply) yes132 (none : Reply)) (tabA yes128 yes129 yes127)))
def ticket1v18 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes101 yes102 yes100) (tabA yes104 yes105 yes103) (tabA yes98 yes99 yes97)) (tabA (tabA yes107 yes108 yes106) (tabA yes110 yes111 yes109) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA yes92 yes93 yes91) (tabA yes95 yes96 yes94) (tabA yes89 yes90 yes88)))
def ticket1v19 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes121 yes122 (none : Reply)) (tabA yes123 yes124 (none : Reply)) (tabA yes120 (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) yes125 (none : Reply)) (tabA (none : Reply) yes126 (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA yes115 yes116 yes114) (tabA yes118 yes119 yes117) (tabA yes113 (none : Reply) yes112)))
def ticket1v20 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes79 yes80 yes78) (tabA yes81 yes82 (none : Reply)) (tabA yes76 yes77 yes75)) (tabA (tabA yes84 yes85 yes83) (tabA yes86 yes87 (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA yes71 yes72 yes70) (tabA yes73 yes74 (none : Reply)) (tabA yes68 yes69 yes67)))
def ticket1v24 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes61 yes62 (none : Reply)) (tabA (none : Reply) yes63 (none : Reply)) (tabA yes59 yes60 yes58)) (tabA (tabA yes64 yes65 (none : Reply)) (tabA (none : Reply) yes66 (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA yes55 yes56 (none : Reply)) (tabA (none : Reply) yes57 (none : Reply)) (tabA yes53 yes54 yes52)))
def ticket1v26 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes44 yes45 yes43) (tabA yes46 yes47 (none : Reply)) (tabA yes41 yes42 yes40)) (tabA (tabA yes48 yes49 (none : Reply)) (tabA yes50 yes51 (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA yes36 yes37 yes35) (tabA yes38 yes39 (none : Reply)) (tabA yes33 yes34 yes32)))
def house1 : Arc → Arc → Arc → Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA ticket1v0 empty3 empty3) (tabA empty3 empty3 empty3) (tabA empty3 empty3 empty3)) (tabA (tabA empty3 empty3 empty3) (tabA empty3 empty3 empty3) (tabA empty3 empty3 empty3)) (tabA (tabA ticket1v18 ticket1v19 ticket1v20) (tabA empty3 empty3 empty3) (tabA ticket1v24 empty3 ticket1v26)))
def ticket2v0 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes273 (none : Reply) yes272) (tabA yes275 yes276 yes274) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA yes278 yes279 yes277) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket2v1 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA yes281 (none : Reply) yes280) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA yes283 (none : Reply) yes282) (tabA yes285 yes286 yes284) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket2v4 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA yes288 (none : Reply) yes287) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket2v6 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes248 yes249 yes247) (tabA yes251 yes252 yes250) (tabA yes246 (none : Reply) yes245)) (tabA (tabA yes255 yes256 (none : Reply)) (tabA yes257 yes258 (none : Reply)) (tabA yes253 yes254 (none : Reply))) (tabA (tabA yes241 (none : Reply) yes240) (tabA yes243 yes244 yes242) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket2v7 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes262 yes263 yes261) (tabA yes265 yes266 yes264) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA yes268 yes269 (none : Reply)) (tabA yes270 yes271 (none : Reply)) (tabA yes267 (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA yes260 (none : Reply) yes259) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket2v8 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes234 yes235 yes233) (tabA yes236 yes237 (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA yes238 yes239 (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA yes229 yes230 yes228) (tabA yes231 yes232 (none : Reply)) (tabA yes227 (none : Reply) yes226)))
def ticket2v18 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes201 (none : Reply) yes200) (tabA yes203 yes204 yes202) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA yes206 yes207 yes205) (tabA yes209 yes210 yes208) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket2v19 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA yes212 (none : Reply) yes211) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA yes214 yes215 yes213) (tabA yes217 yes218 yes216) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket2v20 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes191 yes192 yes190) (tabA yes193 yes194 (none : Reply)) (tabA yes189 (none : Reply) yes188)) (tabA (tabA yes196 yes197 yes195) (tabA yes198 yes199 (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket2v21 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA yes220 (none : Reply) yes219) (tabA yes222 yes223 yes221) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket2v22 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA yes225 (none : Reply) yes224) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket2v24 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes165 yes166 yes164) (tabA yes168 yes169 yes167) (tabA yes162 yes163 yes161)) (tabA (tabA yes170 yes171 (none : Reply)) (tabA yes172 yes173 (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA yes157 (none : Reply) yes156) (tabA yes159 yes160 yes158) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket2v25 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes179 yes180 yes178) (tabA yes182 yes183 yes181) (tabA yes177 (none : Reply) yes176)) (tabA (tabA yes184 yes185 (none : Reply)) (tabA yes186 yes187 (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA yes175 (none : Reply) yes174) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket2v26 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes148 yes149 yes147) (tabA yes150 yes151 (none : Reply)) (tabA yes145 yes146 yes144)) (tabA (tabA yes152 yes153 (none : Reply)) (tabA yes154 yes155 (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA yes140 yes141 yes139) (tabA yes142 yes143 (none : Reply)) (tabA yes138 (none : Reply) yes137)))
def house2 : Arc → Arc → Arc → Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA ticket2v0 ticket2v1 empty3) (tabA empty3 ticket2v4 empty3) (tabA ticket2v6 ticket2v7 ticket2v8)) (tabA (tabA empty3 empty3 empty3) (tabA empty3 empty3 empty3) (tabA empty3 empty3 empty3)) (tabA (tabA ticket2v18 ticket2v19 ticket2v20) (tabA ticket2v21 ticket2v22 empty3) (tabA ticket2v24 ticket2v25 ticket2v26)))
def ticket3v0 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes367 (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA yes371 yes372 (none : Reply)) (tabA (none : Reply) yes373 (none : Reply)) (tabA yes369 yes370 yes368)) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket3v2 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes357 yes358 yes356) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA yes355 (none : Reply) yes354)) (tabA (tabA yes363 yes364 yes362) (tabA yes365 yes366 (none : Reply)) (tabA yes360 yes361 yes359)) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket3v3 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA yes382 (none : Reply) yes381) (tabA yes384 yes385 yes383) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket3v4 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA yes387 (none : Reply) yes386) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket3v5 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA yes377 yes378 yes376) (tabA yes379 yes380 (none : Reply)) (tabA yes375 (none : Reply) yes374)) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket3v12 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA yes393 (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket3v14 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA yes391 yes392 yes390) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA yes389 (none : Reply) yes388)) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket3v18 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes329 (none : Reply) yes328) (tabA yes331 yes332 yes330) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA yes334 yes335 yes333) (tabA yes337 yes338 yes336) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket3v19 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA yes340 (none : Reply) yes339) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA yes342 yes343 yes341) (tabA yes345 yes346 yes344) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket3v20 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes319 yes320 yes318) (tabA yes321 yes322 (none : Reply)) (tabA yes317 (none : Reply) yes316)) (tabA (tabA yes324 yes325 yes323) (tabA yes326 yes327 (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket3v21 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA yes348 (none : Reply) yes347) (tabA yes350 yes351 yes349) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket3v22 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA yes353 (none : Reply) yes352) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket3v24 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes310 yes311 (none : Reply)) (tabA (none : Reply) yes312 (none : Reply)) (tabA yes308 yes309 yes307)) (tabA (tabA yes313 yes314 (none : Reply)) (tabA (none : Reply) yes315 (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA yes306 (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket3v26 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes298 yes299 yes297) (tabA yes300 yes301 (none : Reply)) (tabA yes295 yes296 yes294)) (tabA (tabA yes302 yes303 (none : Reply)) (tabA yes304 yes305 (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA yes292 yes293 yes291) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA yes290 (none : Reply) yes289)))
def house3 : Arc → Arc → Arc → Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA ticket3v0 empty3 ticket3v2) (tabA ticket3v3 ticket3v4 ticket3v5) (tabA empty3 empty3 empty3)) (tabA (tabA empty3 empty3 empty3) (tabA ticket3v12 empty3 ticket3v14) (tabA empty3 empty3 empty3)) (tabA (tabA ticket3v18 ticket3v19 ticket3v20) (tabA ticket3v21 ticket3v22 empty3) (tabA ticket3v24 empty3 ticket3v26)))
def ticket4v0 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes425 (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket4v18 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes422 (none : Reply) yes421) (tabA yes423 (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket4v19 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA yes424 (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket4v20 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes417 yes418 yes416) (tabA yes419 (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) yes420) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket4v24 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes412 yes413 (none : Reply)) (tabA (none : Reply) yes414 (none : Reply)) (tabA yes410 yes411 yes409)) (tabA (tabA yes415 (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA yes408 (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))))
def ticket4v26 : Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA yes403 yes404 yes402) (tabA yes405 yes406 (none : Reply)) (tabA yes400 yes401 yes399)) (tabA (tabA yes407 (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA (none : Reply) (none : Reply) (none : Reply))) (tabA (tabA yes397 yes398 yes396) (tabA (none : Reply) (none : Reply) (none : Reply)) (tabA yes395 (none : Reply) yes394)))
def house4 : Arc → Arc → Arc → Arc → Arc → Arc → Reply :=
  (tabA (tabA (tabA ticket4v0 empty3 empty3) (tabA empty3 empty3 empty3) (tabA empty3 empty3 empty3)) (tabA (tabA empty3 empty3 empty3) (tabA empty3 empty3 empty3) (tabA empty3 empty3 empty3)) (tabA (tabA ticket4v18 ticket4v19 ticket4v20) (tabA empty3 empty3 empty3) (tabA ticket4v24 empty3 ticket4v26)))
def proofFor (w : Frame) : Reply :=
  (tabB (tabB (tabB (tabB house0 house1) (tabB empty6 house2)) (tabB (tabB empty6 empty6) (tabB empty6 house3))) (tabB (tabB (tabB empty6 empty6) (tabB empty6 empty6)) (tabB (tabB empty6 empty6) (tabB empty6 house4))))
    w.s.p w.s.q w.j.r w.k.r w.s.a w.j.b w.j.d w.k.b w.k.d w.m

theorem check0x0 : overFrame (finalCheck lp proofFor) ⟨false,false,gap⟩ ⟨false,gap,gap⟩ = true := by decide +kernel
theorem check0x1 : overFrame (finalCheck lp proofFor) ⟨false,false,gap⟩ ⟨false,gap,plus⟩ = true := by decide +kernel
theorem check0x2 : overFrame (finalCheck lp proofFor) ⟨false,false,gap⟩ ⟨false,gap,minus⟩ = true := by decide +kernel
theorem check0x3 : overFrame (finalCheck lp proofFor) ⟨false,false,gap⟩ ⟨false,plus,gap⟩ = true := by decide +kernel
theorem check0x4 : overFrame (finalCheck lp proofFor) ⟨false,false,gap⟩ ⟨false,plus,plus⟩ = true := by decide +kernel
theorem check0x5 : overFrame (finalCheck lp proofFor) ⟨false,false,gap⟩ ⟨false,plus,minus⟩ = true := by decide +kernel
theorem check0x6 : overFrame (finalCheck lp proofFor) ⟨false,false,gap⟩ ⟨false,minus,gap⟩ = true := by decide +kernel
theorem check0x7 : overFrame (finalCheck lp proofFor) ⟨false,false,gap⟩ ⟨false,minus,plus⟩ = true := by decide +kernel
theorem check0x8 : overFrame (finalCheck lp proofFor) ⟨false,false,gap⟩ ⟨false,minus,minus⟩ = true := by decide +kernel
theorem check0x9 : overFrame (finalCheck lp proofFor) ⟨false,false,gap⟩ ⟨true,gap,gap⟩ = true := by decide +kernel
theorem check0x10 : overFrame (finalCheck lp proofFor) ⟨false,false,gap⟩ ⟨true,gap,plus⟩ = true := by decide +kernel
theorem check0x11 : overFrame (finalCheck lp proofFor) ⟨false,false,gap⟩ ⟨true,gap,minus⟩ = true := by decide +kernel
theorem check0x12 : overFrame (finalCheck lp proofFor) ⟨false,false,gap⟩ ⟨true,plus,gap⟩ = true := by decide +kernel
theorem check0x13 : overFrame (finalCheck lp proofFor) ⟨false,false,gap⟩ ⟨true,plus,plus⟩ = true := by decide +kernel
theorem check0x14 : overFrame (finalCheck lp proofFor) ⟨false,false,gap⟩ ⟨true,plus,minus⟩ = true := by decide +kernel
theorem check0x15 : overFrame (finalCheck lp proofFor) ⟨false,false,gap⟩ ⟨true,minus,gap⟩ = true := by decide +kernel
theorem check0x16 : overFrame (finalCheck lp proofFor) ⟨false,false,gap⟩ ⟨true,minus,plus⟩ = true := by decide +kernel
theorem check0x17 : overFrame (finalCheck lp proofFor) ⟨false,false,gap⟩ ⟨true,minus,minus⟩ = true := by decide +kernel
theorem part0 : ∀ j, overFrame (finalCheck lp proofFor) ⟨false,false,gap⟩ j = true := by
  rintro ⟨r,b,d⟩
  cases r <;> cases b <;> cases d
  · exact check0x0
  · exact check0x1
  · exact check0x2
  · exact check0x3
  · exact check0x4
  · exact check0x5
  · exact check0x6
  · exact check0x7
  · exact check0x8
  · exact check0x9
  · exact check0x10
  · exact check0x11
  · exact check0x12
  · exact check0x13
  · exact check0x14
  · exact check0x15
  · exact check0x16
  · exact check0x17
theorem check1x0 : overFrame (finalCheck lp proofFor) ⟨false,false,plus⟩ ⟨false,gap,gap⟩ = true := by decide +kernel
theorem check1x1 : overFrame (finalCheck lp proofFor) ⟨false,false,plus⟩ ⟨false,gap,plus⟩ = true := by decide +kernel
theorem check1x2 : overFrame (finalCheck lp proofFor) ⟨false,false,plus⟩ ⟨false,gap,minus⟩ = true := by decide +kernel
theorem check1x3 : overFrame (finalCheck lp proofFor) ⟨false,false,plus⟩ ⟨false,plus,gap⟩ = true := by decide +kernel
theorem check1x4 : overFrame (finalCheck lp proofFor) ⟨false,false,plus⟩ ⟨false,plus,plus⟩ = true := by decide +kernel
theorem check1x5 : overFrame (finalCheck lp proofFor) ⟨false,false,plus⟩ ⟨false,plus,minus⟩ = true := by decide +kernel
theorem check1x6 : overFrame (finalCheck lp proofFor) ⟨false,false,plus⟩ ⟨false,minus,gap⟩ = true := by decide +kernel
theorem check1x7 : overFrame (finalCheck lp proofFor) ⟨false,false,plus⟩ ⟨false,minus,plus⟩ = true := by decide +kernel
theorem check1x8 : overFrame (finalCheck lp proofFor) ⟨false,false,plus⟩ ⟨false,minus,minus⟩ = true := by decide +kernel
theorem check1x9 : overFrame (finalCheck lp proofFor) ⟨false,false,plus⟩ ⟨true,gap,gap⟩ = true := by decide +kernel
theorem check1x10 : overFrame (finalCheck lp proofFor) ⟨false,false,plus⟩ ⟨true,gap,plus⟩ = true := by decide +kernel
theorem check1x11 : overFrame (finalCheck lp proofFor) ⟨false,false,plus⟩ ⟨true,gap,minus⟩ = true := by decide +kernel
theorem check1x12 : overFrame (finalCheck lp proofFor) ⟨false,false,plus⟩ ⟨true,plus,gap⟩ = true := by decide +kernel
theorem check1x13 : overFrame (finalCheck lp proofFor) ⟨false,false,plus⟩ ⟨true,plus,plus⟩ = true := by decide +kernel
theorem check1x14 : overFrame (finalCheck lp proofFor) ⟨false,false,plus⟩ ⟨true,plus,minus⟩ = true := by decide +kernel
theorem check1x15 : overFrame (finalCheck lp proofFor) ⟨false,false,plus⟩ ⟨true,minus,gap⟩ = true := by decide +kernel
theorem check1x16 : overFrame (finalCheck lp proofFor) ⟨false,false,plus⟩ ⟨true,minus,plus⟩ = true := by decide +kernel
theorem check1x17 : overFrame (finalCheck lp proofFor) ⟨false,false,plus⟩ ⟨true,minus,minus⟩ = true := by decide +kernel
theorem part1 : ∀ j, overFrame (finalCheck lp proofFor) ⟨false,false,plus⟩ j = true := by
  rintro ⟨r,b,d⟩
  cases r <;> cases b <;> cases d
  · exact check1x0
  · exact check1x1
  · exact check1x2
  · exact check1x3
  · exact check1x4
  · exact check1x5
  · exact check1x6
  · exact check1x7
  · exact check1x8
  · exact check1x9
  · exact check1x10
  · exact check1x11
  · exact check1x12
  · exact check1x13
  · exact check1x14
  · exact check1x15
  · exact check1x16
  · exact check1x17
theorem check2x0 : overFrame (finalCheck lp proofFor) ⟨false,false,minus⟩ ⟨false,gap,gap⟩ = true := by decide +kernel
theorem check2x1 : overFrame (finalCheck lp proofFor) ⟨false,false,minus⟩ ⟨false,gap,plus⟩ = true := by decide +kernel
theorem check2x2 : overFrame (finalCheck lp proofFor) ⟨false,false,minus⟩ ⟨false,gap,minus⟩ = true := by decide +kernel
theorem check2x3 : overFrame (finalCheck lp proofFor) ⟨false,false,minus⟩ ⟨false,plus,gap⟩ = true := by decide +kernel
theorem check2x4 : overFrame (finalCheck lp proofFor) ⟨false,false,minus⟩ ⟨false,plus,plus⟩ = true := by decide +kernel
theorem check2x5 : overFrame (finalCheck lp proofFor) ⟨false,false,minus⟩ ⟨false,plus,minus⟩ = true := by decide +kernel
theorem check2x6 : overFrame (finalCheck lp proofFor) ⟨false,false,minus⟩ ⟨false,minus,gap⟩ = true := by decide +kernel
theorem check2x7 : overFrame (finalCheck lp proofFor) ⟨false,false,minus⟩ ⟨false,minus,plus⟩ = true := by decide +kernel
theorem check2x8 : overFrame (finalCheck lp proofFor) ⟨false,false,minus⟩ ⟨false,minus,minus⟩ = true := by decide +kernel
theorem check2x9 : overFrame (finalCheck lp proofFor) ⟨false,false,minus⟩ ⟨true,gap,gap⟩ = true := by decide +kernel
theorem check2x10 : overFrame (finalCheck lp proofFor) ⟨false,false,minus⟩ ⟨true,gap,plus⟩ = true := by decide +kernel
theorem check2x11 : overFrame (finalCheck lp proofFor) ⟨false,false,minus⟩ ⟨true,gap,minus⟩ = true := by decide +kernel
theorem check2x12 : overFrame (finalCheck lp proofFor) ⟨false,false,minus⟩ ⟨true,plus,gap⟩ = true := by decide +kernel
theorem check2x13 : overFrame (finalCheck lp proofFor) ⟨false,false,minus⟩ ⟨true,plus,plus⟩ = true := by decide +kernel
theorem check2x14 : overFrame (finalCheck lp proofFor) ⟨false,false,minus⟩ ⟨true,plus,minus⟩ = true := by decide +kernel
theorem check2x15 : overFrame (finalCheck lp proofFor) ⟨false,false,minus⟩ ⟨true,minus,gap⟩ = true := by decide +kernel
theorem check2x16 : overFrame (finalCheck lp proofFor) ⟨false,false,minus⟩ ⟨true,minus,plus⟩ = true := by decide +kernel
theorem check2x17 : overFrame (finalCheck lp proofFor) ⟨false,false,minus⟩ ⟨true,minus,minus⟩ = true := by decide +kernel
theorem part2 : ∀ j, overFrame (finalCheck lp proofFor) ⟨false,false,minus⟩ j = true := by
  rintro ⟨r,b,d⟩
  cases r <;> cases b <;> cases d
  · exact check2x0
  · exact check2x1
  · exact check2x2
  · exact check2x3
  · exact check2x4
  · exact check2x5
  · exact check2x6
  · exact check2x7
  · exact check2x8
  · exact check2x9
  · exact check2x10
  · exact check2x11
  · exact check2x12
  · exact check2x13
  · exact check2x14
  · exact check2x15
  · exact check2x16
  · exact check2x17
theorem check3x0 : overFrame (finalCheck lp proofFor) ⟨false,true,gap⟩ ⟨false,gap,gap⟩ = true := by decide +kernel
theorem check3x1 : overFrame (finalCheck lp proofFor) ⟨false,true,gap⟩ ⟨false,gap,plus⟩ = true := by decide +kernel
theorem check3x2 : overFrame (finalCheck lp proofFor) ⟨false,true,gap⟩ ⟨false,gap,minus⟩ = true := by decide +kernel
theorem check3x3 : overFrame (finalCheck lp proofFor) ⟨false,true,gap⟩ ⟨false,plus,gap⟩ = true := by decide +kernel
theorem check3x4 : overFrame (finalCheck lp proofFor) ⟨false,true,gap⟩ ⟨false,plus,plus⟩ = true := by decide +kernel
theorem check3x5 : overFrame (finalCheck lp proofFor) ⟨false,true,gap⟩ ⟨false,plus,minus⟩ = true := by decide +kernel
theorem check3x6 : overFrame (finalCheck lp proofFor) ⟨false,true,gap⟩ ⟨false,minus,gap⟩ = true := by decide +kernel
theorem check3x7 : overFrame (finalCheck lp proofFor) ⟨false,true,gap⟩ ⟨false,minus,plus⟩ = true := by decide +kernel
theorem check3x8 : overFrame (finalCheck lp proofFor) ⟨false,true,gap⟩ ⟨false,minus,minus⟩ = true := by decide +kernel
theorem check3x9 : overFrame (finalCheck lp proofFor) ⟨false,true,gap⟩ ⟨true,gap,gap⟩ = true := by decide +kernel
theorem check3x10 : overFrame (finalCheck lp proofFor) ⟨false,true,gap⟩ ⟨true,gap,plus⟩ = true := by decide +kernel
theorem check3x11 : overFrame (finalCheck lp proofFor) ⟨false,true,gap⟩ ⟨true,gap,minus⟩ = true := by decide +kernel
theorem check3x12 : overFrame (finalCheck lp proofFor) ⟨false,true,gap⟩ ⟨true,plus,gap⟩ = true := by decide +kernel
theorem check3x13 : overFrame (finalCheck lp proofFor) ⟨false,true,gap⟩ ⟨true,plus,plus⟩ = true := by decide +kernel
theorem check3x14 : overFrame (finalCheck lp proofFor) ⟨false,true,gap⟩ ⟨true,plus,minus⟩ = true := by decide +kernel
theorem check3x15 : overFrame (finalCheck lp proofFor) ⟨false,true,gap⟩ ⟨true,minus,gap⟩ = true := by decide +kernel
theorem check3x16 : overFrame (finalCheck lp proofFor) ⟨false,true,gap⟩ ⟨true,minus,plus⟩ = true := by decide +kernel
theorem check3x17 : overFrame (finalCheck lp proofFor) ⟨false,true,gap⟩ ⟨true,minus,minus⟩ = true := by decide +kernel
theorem part3 : ∀ j, overFrame (finalCheck lp proofFor) ⟨false,true,gap⟩ j = true := by
  rintro ⟨r,b,d⟩
  cases r <;> cases b <;> cases d
  · exact check3x0
  · exact check3x1
  · exact check3x2
  · exact check3x3
  · exact check3x4
  · exact check3x5
  · exact check3x6
  · exact check3x7
  · exact check3x8
  · exact check3x9
  · exact check3x10
  · exact check3x11
  · exact check3x12
  · exact check3x13
  · exact check3x14
  · exact check3x15
  · exact check3x16
  · exact check3x17
theorem check4x0 : overFrame (finalCheck lp proofFor) ⟨false,true,plus⟩ ⟨false,gap,gap⟩ = true := by decide +kernel
theorem check4x1 : overFrame (finalCheck lp proofFor) ⟨false,true,plus⟩ ⟨false,gap,plus⟩ = true := by decide +kernel
theorem check4x2 : overFrame (finalCheck lp proofFor) ⟨false,true,plus⟩ ⟨false,gap,minus⟩ = true := by decide +kernel
theorem check4x3 : overFrame (finalCheck lp proofFor) ⟨false,true,plus⟩ ⟨false,plus,gap⟩ = true := by decide +kernel
theorem check4x4 : overFrame (finalCheck lp proofFor) ⟨false,true,plus⟩ ⟨false,plus,plus⟩ = true := by decide +kernel
theorem check4x5 : overFrame (finalCheck lp proofFor) ⟨false,true,plus⟩ ⟨false,plus,minus⟩ = true := by decide +kernel
theorem check4x6 : overFrame (finalCheck lp proofFor) ⟨false,true,plus⟩ ⟨false,minus,gap⟩ = true := by decide +kernel
theorem check4x7 : overFrame (finalCheck lp proofFor) ⟨false,true,plus⟩ ⟨false,minus,plus⟩ = true := by decide +kernel
theorem check4x8 : overFrame (finalCheck lp proofFor) ⟨false,true,plus⟩ ⟨false,minus,minus⟩ = true := by decide +kernel
theorem check4x9 : overFrame (finalCheck lp proofFor) ⟨false,true,plus⟩ ⟨true,gap,gap⟩ = true := by decide +kernel
theorem check4x10 : overFrame (finalCheck lp proofFor) ⟨false,true,plus⟩ ⟨true,gap,plus⟩ = true := by decide +kernel
theorem check4x11 : overFrame (finalCheck lp proofFor) ⟨false,true,plus⟩ ⟨true,gap,minus⟩ = true := by decide +kernel
theorem check4x12 : overFrame (finalCheck lp proofFor) ⟨false,true,plus⟩ ⟨true,plus,gap⟩ = true := by decide +kernel
theorem check4x13 : overFrame (finalCheck lp proofFor) ⟨false,true,plus⟩ ⟨true,plus,plus⟩ = true := by decide +kernel
theorem check4x14 : overFrame (finalCheck lp proofFor) ⟨false,true,plus⟩ ⟨true,plus,minus⟩ = true := by decide +kernel
theorem check4x15 : overFrame (finalCheck lp proofFor) ⟨false,true,plus⟩ ⟨true,minus,gap⟩ = true := by decide +kernel
theorem check4x16 : overFrame (finalCheck lp proofFor) ⟨false,true,plus⟩ ⟨true,minus,plus⟩ = true := by decide +kernel
theorem check4x17 : overFrame (finalCheck lp proofFor) ⟨false,true,plus⟩ ⟨true,minus,minus⟩ = true := by decide +kernel
theorem part4 : ∀ j, overFrame (finalCheck lp proofFor) ⟨false,true,plus⟩ j = true := by
  rintro ⟨r,b,d⟩
  cases r <;> cases b <;> cases d
  · exact check4x0
  · exact check4x1
  · exact check4x2
  · exact check4x3
  · exact check4x4
  · exact check4x5
  · exact check4x6
  · exact check4x7
  · exact check4x8
  · exact check4x9
  · exact check4x10
  · exact check4x11
  · exact check4x12
  · exact check4x13
  · exact check4x14
  · exact check4x15
  · exact check4x16
  · exact check4x17
theorem check5x0 : overFrame (finalCheck lp proofFor) ⟨false,true,minus⟩ ⟨false,gap,gap⟩ = true := by decide +kernel
theorem check5x1 : overFrame (finalCheck lp proofFor) ⟨false,true,minus⟩ ⟨false,gap,plus⟩ = true := by decide +kernel
theorem check5x2 : overFrame (finalCheck lp proofFor) ⟨false,true,minus⟩ ⟨false,gap,minus⟩ = true := by decide +kernel
theorem check5x3 : overFrame (finalCheck lp proofFor) ⟨false,true,minus⟩ ⟨false,plus,gap⟩ = true := by decide +kernel
theorem check5x4 : overFrame (finalCheck lp proofFor) ⟨false,true,minus⟩ ⟨false,plus,plus⟩ = true := by decide +kernel
theorem check5x5 : overFrame (finalCheck lp proofFor) ⟨false,true,minus⟩ ⟨false,plus,minus⟩ = true := by decide +kernel
theorem check5x6 : overFrame (finalCheck lp proofFor) ⟨false,true,minus⟩ ⟨false,minus,gap⟩ = true := by decide +kernel
theorem check5x7 : overFrame (finalCheck lp proofFor) ⟨false,true,minus⟩ ⟨false,minus,plus⟩ = true := by decide +kernel
theorem check5x8 : overFrame (finalCheck lp proofFor) ⟨false,true,minus⟩ ⟨false,minus,minus⟩ = true := by decide +kernel
theorem check5x9 : overFrame (finalCheck lp proofFor) ⟨false,true,minus⟩ ⟨true,gap,gap⟩ = true := by decide +kernel
theorem check5x10 : overFrame (finalCheck lp proofFor) ⟨false,true,minus⟩ ⟨true,gap,plus⟩ = true := by decide +kernel
theorem check5x11 : overFrame (finalCheck lp proofFor) ⟨false,true,minus⟩ ⟨true,gap,minus⟩ = true := by decide +kernel
theorem check5x12 : overFrame (finalCheck lp proofFor) ⟨false,true,minus⟩ ⟨true,plus,gap⟩ = true := by decide +kernel
theorem check5x13 : overFrame (finalCheck lp proofFor) ⟨false,true,minus⟩ ⟨true,plus,plus⟩ = true := by decide +kernel
theorem check5x14 : overFrame (finalCheck lp proofFor) ⟨false,true,minus⟩ ⟨true,plus,minus⟩ = true := by decide +kernel
theorem check5x15 : overFrame (finalCheck lp proofFor) ⟨false,true,minus⟩ ⟨true,minus,gap⟩ = true := by decide +kernel
theorem check5x16 : overFrame (finalCheck lp proofFor) ⟨false,true,minus⟩ ⟨true,minus,plus⟩ = true := by decide +kernel
theorem check5x17 : overFrame (finalCheck lp proofFor) ⟨false,true,minus⟩ ⟨true,minus,minus⟩ = true := by decide +kernel
theorem part5 : ∀ j, overFrame (finalCheck lp proofFor) ⟨false,true,minus⟩ j = true := by
  rintro ⟨r,b,d⟩
  cases r <;> cases b <;> cases d
  · exact check5x0
  · exact check5x1
  · exact check5x2
  · exact check5x3
  · exact check5x4
  · exact check5x5
  · exact check5x6
  · exact check5x7
  · exact check5x8
  · exact check5x9
  · exact check5x10
  · exact check5x11
  · exact check5x12
  · exact check5x13
  · exact check5x14
  · exact check5x15
  · exact check5x16
  · exact check5x17
theorem check6x0 : overFrame (finalCheck lp proofFor) ⟨true,false,gap⟩ ⟨false,gap,gap⟩ = true := by decide +kernel
theorem check6x1 : overFrame (finalCheck lp proofFor) ⟨true,false,gap⟩ ⟨false,gap,plus⟩ = true := by decide +kernel
theorem check6x2 : overFrame (finalCheck lp proofFor) ⟨true,false,gap⟩ ⟨false,gap,minus⟩ = true := by decide +kernel
theorem check6x3 : overFrame (finalCheck lp proofFor) ⟨true,false,gap⟩ ⟨false,plus,gap⟩ = true := by decide +kernel
theorem check6x4 : overFrame (finalCheck lp proofFor) ⟨true,false,gap⟩ ⟨false,plus,plus⟩ = true := by decide +kernel
theorem check6x5 : overFrame (finalCheck lp proofFor) ⟨true,false,gap⟩ ⟨false,plus,minus⟩ = true := by decide +kernel
theorem check6x6 : overFrame (finalCheck lp proofFor) ⟨true,false,gap⟩ ⟨false,minus,gap⟩ = true := by decide +kernel
theorem check6x7 : overFrame (finalCheck lp proofFor) ⟨true,false,gap⟩ ⟨false,minus,plus⟩ = true := by decide +kernel
theorem check6x8 : overFrame (finalCheck lp proofFor) ⟨true,false,gap⟩ ⟨false,minus,minus⟩ = true := by decide +kernel
theorem check6x9 : overFrame (finalCheck lp proofFor) ⟨true,false,gap⟩ ⟨true,gap,gap⟩ = true := by decide +kernel
theorem check6x10 : overFrame (finalCheck lp proofFor) ⟨true,false,gap⟩ ⟨true,gap,plus⟩ = true := by decide +kernel
theorem check6x11 : overFrame (finalCheck lp proofFor) ⟨true,false,gap⟩ ⟨true,gap,minus⟩ = true := by decide +kernel
theorem check6x12 : overFrame (finalCheck lp proofFor) ⟨true,false,gap⟩ ⟨true,plus,gap⟩ = true := by decide +kernel
theorem check6x13 : overFrame (finalCheck lp proofFor) ⟨true,false,gap⟩ ⟨true,plus,plus⟩ = true := by decide +kernel
theorem check6x14 : overFrame (finalCheck lp proofFor) ⟨true,false,gap⟩ ⟨true,plus,minus⟩ = true := by decide +kernel
theorem check6x15 : overFrame (finalCheck lp proofFor) ⟨true,false,gap⟩ ⟨true,minus,gap⟩ = true := by decide +kernel
theorem check6x16 : overFrame (finalCheck lp proofFor) ⟨true,false,gap⟩ ⟨true,minus,plus⟩ = true := by decide +kernel
theorem check6x17 : overFrame (finalCheck lp proofFor) ⟨true,false,gap⟩ ⟨true,minus,minus⟩ = true := by decide +kernel
theorem part6 : ∀ j, overFrame (finalCheck lp proofFor) ⟨true,false,gap⟩ j = true := by
  rintro ⟨r,b,d⟩
  cases r <;> cases b <;> cases d
  · exact check6x0
  · exact check6x1
  · exact check6x2
  · exact check6x3
  · exact check6x4
  · exact check6x5
  · exact check6x6
  · exact check6x7
  · exact check6x8
  · exact check6x9
  · exact check6x10
  · exact check6x11
  · exact check6x12
  · exact check6x13
  · exact check6x14
  · exact check6x15
  · exact check6x16
  · exact check6x17
theorem check7x0 : overFrame (finalCheck lp proofFor) ⟨true,false,plus⟩ ⟨false,gap,gap⟩ = true := by decide +kernel
theorem check7x1 : overFrame (finalCheck lp proofFor) ⟨true,false,plus⟩ ⟨false,gap,plus⟩ = true := by decide +kernel
theorem check7x2 : overFrame (finalCheck lp proofFor) ⟨true,false,plus⟩ ⟨false,gap,minus⟩ = true := by decide +kernel
theorem check7x3 : overFrame (finalCheck lp proofFor) ⟨true,false,plus⟩ ⟨false,plus,gap⟩ = true := by decide +kernel
theorem check7x4 : overFrame (finalCheck lp proofFor) ⟨true,false,plus⟩ ⟨false,plus,plus⟩ = true := by decide +kernel
theorem check7x5 : overFrame (finalCheck lp proofFor) ⟨true,false,plus⟩ ⟨false,plus,minus⟩ = true := by decide +kernel
theorem check7x6 : overFrame (finalCheck lp proofFor) ⟨true,false,plus⟩ ⟨false,minus,gap⟩ = true := by decide +kernel
theorem check7x7 : overFrame (finalCheck lp proofFor) ⟨true,false,plus⟩ ⟨false,minus,plus⟩ = true := by decide +kernel
theorem check7x8 : overFrame (finalCheck lp proofFor) ⟨true,false,plus⟩ ⟨false,minus,minus⟩ = true := by decide +kernel
theorem check7x9 : overFrame (finalCheck lp proofFor) ⟨true,false,plus⟩ ⟨true,gap,gap⟩ = true := by decide +kernel
theorem check7x10 : overFrame (finalCheck lp proofFor) ⟨true,false,plus⟩ ⟨true,gap,plus⟩ = true := by decide +kernel
theorem check7x11 : overFrame (finalCheck lp proofFor) ⟨true,false,plus⟩ ⟨true,gap,minus⟩ = true := by decide +kernel
theorem check7x12 : overFrame (finalCheck lp proofFor) ⟨true,false,plus⟩ ⟨true,plus,gap⟩ = true := by decide +kernel
theorem check7x13 : overFrame (finalCheck lp proofFor) ⟨true,false,plus⟩ ⟨true,plus,plus⟩ = true := by decide +kernel
theorem check7x14 : overFrame (finalCheck lp proofFor) ⟨true,false,plus⟩ ⟨true,plus,minus⟩ = true := by decide +kernel
theorem check7x15 : overFrame (finalCheck lp proofFor) ⟨true,false,plus⟩ ⟨true,minus,gap⟩ = true := by decide +kernel
theorem check7x16 : overFrame (finalCheck lp proofFor) ⟨true,false,plus⟩ ⟨true,minus,plus⟩ = true := by decide +kernel
theorem check7x17 : overFrame (finalCheck lp proofFor) ⟨true,false,plus⟩ ⟨true,minus,minus⟩ = true := by decide +kernel
theorem part7 : ∀ j, overFrame (finalCheck lp proofFor) ⟨true,false,plus⟩ j = true := by
  rintro ⟨r,b,d⟩
  cases r <;> cases b <;> cases d
  · exact check7x0
  · exact check7x1
  · exact check7x2
  · exact check7x3
  · exact check7x4
  · exact check7x5
  · exact check7x6
  · exact check7x7
  · exact check7x8
  · exact check7x9
  · exact check7x10
  · exact check7x11
  · exact check7x12
  · exact check7x13
  · exact check7x14
  · exact check7x15
  · exact check7x16
  · exact check7x17
theorem check8x0 : overFrame (finalCheck lp proofFor) ⟨true,false,minus⟩ ⟨false,gap,gap⟩ = true := by decide +kernel
theorem check8x1 : overFrame (finalCheck lp proofFor) ⟨true,false,minus⟩ ⟨false,gap,plus⟩ = true := by decide +kernel
theorem check8x2 : overFrame (finalCheck lp proofFor) ⟨true,false,minus⟩ ⟨false,gap,minus⟩ = true := by decide +kernel
theorem check8x3 : overFrame (finalCheck lp proofFor) ⟨true,false,minus⟩ ⟨false,plus,gap⟩ = true := by decide +kernel
theorem check8x4 : overFrame (finalCheck lp proofFor) ⟨true,false,minus⟩ ⟨false,plus,plus⟩ = true := by decide +kernel
theorem check8x5 : overFrame (finalCheck lp proofFor) ⟨true,false,minus⟩ ⟨false,plus,minus⟩ = true := by decide +kernel
theorem check8x6 : overFrame (finalCheck lp proofFor) ⟨true,false,minus⟩ ⟨false,minus,gap⟩ = true := by decide +kernel
theorem check8x7 : overFrame (finalCheck lp proofFor) ⟨true,false,minus⟩ ⟨false,minus,plus⟩ = true := by decide +kernel
theorem check8x8 : overFrame (finalCheck lp proofFor) ⟨true,false,minus⟩ ⟨false,minus,minus⟩ = true := by decide +kernel
theorem check8x9 : overFrame (finalCheck lp proofFor) ⟨true,false,minus⟩ ⟨true,gap,gap⟩ = true := by decide +kernel
theorem check8x10 : overFrame (finalCheck lp proofFor) ⟨true,false,minus⟩ ⟨true,gap,plus⟩ = true := by decide +kernel
theorem check8x11 : overFrame (finalCheck lp proofFor) ⟨true,false,minus⟩ ⟨true,gap,minus⟩ = true := by decide +kernel
theorem check8x12 : overFrame (finalCheck lp proofFor) ⟨true,false,minus⟩ ⟨true,plus,gap⟩ = true := by decide +kernel
theorem check8x13 : overFrame (finalCheck lp proofFor) ⟨true,false,minus⟩ ⟨true,plus,plus⟩ = true := by decide +kernel
theorem check8x14 : overFrame (finalCheck lp proofFor) ⟨true,false,minus⟩ ⟨true,plus,minus⟩ = true := by decide +kernel
theorem check8x15 : overFrame (finalCheck lp proofFor) ⟨true,false,minus⟩ ⟨true,minus,gap⟩ = true := by decide +kernel
theorem check8x16 : overFrame (finalCheck lp proofFor) ⟨true,false,minus⟩ ⟨true,minus,plus⟩ = true := by decide +kernel
theorem check8x17 : overFrame (finalCheck lp proofFor) ⟨true,false,minus⟩ ⟨true,minus,minus⟩ = true := by decide +kernel
theorem part8 : ∀ j, overFrame (finalCheck lp proofFor) ⟨true,false,minus⟩ j = true := by
  rintro ⟨r,b,d⟩
  cases r <;> cases b <;> cases d
  · exact check8x0
  · exact check8x1
  · exact check8x2
  · exact check8x3
  · exact check8x4
  · exact check8x5
  · exact check8x6
  · exact check8x7
  · exact check8x8
  · exact check8x9
  · exact check8x10
  · exact check8x11
  · exact check8x12
  · exact check8x13
  · exact check8x14
  · exact check8x15
  · exact check8x16
  · exact check8x17
theorem check9x0 : overFrame (finalCheck lp proofFor) ⟨true,true,gap⟩ ⟨false,gap,gap⟩ = true := by decide +kernel
theorem check9x1 : overFrame (finalCheck lp proofFor) ⟨true,true,gap⟩ ⟨false,gap,plus⟩ = true := by decide +kernel
theorem check9x2 : overFrame (finalCheck lp proofFor) ⟨true,true,gap⟩ ⟨false,gap,minus⟩ = true := by decide +kernel
theorem check9x3 : overFrame (finalCheck lp proofFor) ⟨true,true,gap⟩ ⟨false,plus,gap⟩ = true := by decide +kernel
theorem check9x4 : overFrame (finalCheck lp proofFor) ⟨true,true,gap⟩ ⟨false,plus,plus⟩ = true := by decide +kernel
theorem check9x5 : overFrame (finalCheck lp proofFor) ⟨true,true,gap⟩ ⟨false,plus,minus⟩ = true := by decide +kernel
theorem check9x6 : overFrame (finalCheck lp proofFor) ⟨true,true,gap⟩ ⟨false,minus,gap⟩ = true := by decide +kernel
theorem check9x7 : overFrame (finalCheck lp proofFor) ⟨true,true,gap⟩ ⟨false,minus,plus⟩ = true := by decide +kernel
theorem check9x8 : overFrame (finalCheck lp proofFor) ⟨true,true,gap⟩ ⟨false,minus,minus⟩ = true := by decide +kernel
theorem check9x9 : overFrame (finalCheck lp proofFor) ⟨true,true,gap⟩ ⟨true,gap,gap⟩ = true := by decide +kernel
theorem check9x10 : overFrame (finalCheck lp proofFor) ⟨true,true,gap⟩ ⟨true,gap,plus⟩ = true := by decide +kernel
theorem check9x11 : overFrame (finalCheck lp proofFor) ⟨true,true,gap⟩ ⟨true,gap,minus⟩ = true := by decide +kernel
theorem check9x12 : overFrame (finalCheck lp proofFor) ⟨true,true,gap⟩ ⟨true,plus,gap⟩ = true := by decide +kernel
theorem check9x13 : overFrame (finalCheck lp proofFor) ⟨true,true,gap⟩ ⟨true,plus,plus⟩ = true := by decide +kernel
theorem check9x14 : overFrame (finalCheck lp proofFor) ⟨true,true,gap⟩ ⟨true,plus,minus⟩ = true := by decide +kernel
theorem check9x15 : overFrame (finalCheck lp proofFor) ⟨true,true,gap⟩ ⟨true,minus,gap⟩ = true := by decide +kernel
theorem check9x16 : overFrame (finalCheck lp proofFor) ⟨true,true,gap⟩ ⟨true,minus,plus⟩ = true := by decide +kernel
theorem check9x17 : overFrame (finalCheck lp proofFor) ⟨true,true,gap⟩ ⟨true,minus,minus⟩ = true := by decide +kernel
theorem part9 : ∀ j, overFrame (finalCheck lp proofFor) ⟨true,true,gap⟩ j = true := by
  rintro ⟨r,b,d⟩
  cases r <;> cases b <;> cases d
  · exact check9x0
  · exact check9x1
  · exact check9x2
  · exact check9x3
  · exact check9x4
  · exact check9x5
  · exact check9x6
  · exact check9x7
  · exact check9x8
  · exact check9x9
  · exact check9x10
  · exact check9x11
  · exact check9x12
  · exact check9x13
  · exact check9x14
  · exact check9x15
  · exact check9x16
  · exact check9x17
theorem check10x0 : overFrame (finalCheck lp proofFor) ⟨true,true,plus⟩ ⟨false,gap,gap⟩ = true := by decide +kernel
theorem check10x1 : overFrame (finalCheck lp proofFor) ⟨true,true,plus⟩ ⟨false,gap,plus⟩ = true := by decide +kernel
theorem check10x2 : overFrame (finalCheck lp proofFor) ⟨true,true,plus⟩ ⟨false,gap,minus⟩ = true := by decide +kernel
theorem check10x3 : overFrame (finalCheck lp proofFor) ⟨true,true,plus⟩ ⟨false,plus,gap⟩ = true := by decide +kernel
theorem check10x4 : overFrame (finalCheck lp proofFor) ⟨true,true,plus⟩ ⟨false,plus,plus⟩ = true := by decide +kernel
theorem check10x5 : overFrame (finalCheck lp proofFor) ⟨true,true,plus⟩ ⟨false,plus,minus⟩ = true := by decide +kernel
theorem check10x6 : overFrame (finalCheck lp proofFor) ⟨true,true,plus⟩ ⟨false,minus,gap⟩ = true := by decide +kernel
theorem check10x7 : overFrame (finalCheck lp proofFor) ⟨true,true,plus⟩ ⟨false,minus,plus⟩ = true := by decide +kernel
theorem check10x8 : overFrame (finalCheck lp proofFor) ⟨true,true,plus⟩ ⟨false,minus,minus⟩ = true := by decide +kernel
theorem check10x9 : overFrame (finalCheck lp proofFor) ⟨true,true,plus⟩ ⟨true,gap,gap⟩ = true := by decide +kernel
theorem check10x10 : overFrame (finalCheck lp proofFor) ⟨true,true,plus⟩ ⟨true,gap,plus⟩ = true := by decide +kernel
theorem check10x11 : overFrame (finalCheck lp proofFor) ⟨true,true,plus⟩ ⟨true,gap,minus⟩ = true := by decide +kernel
theorem check10x12 : overFrame (finalCheck lp proofFor) ⟨true,true,plus⟩ ⟨true,plus,gap⟩ = true := by decide +kernel
theorem check10x13 : overFrame (finalCheck lp proofFor) ⟨true,true,plus⟩ ⟨true,plus,plus⟩ = true := by decide +kernel
theorem check10x14 : overFrame (finalCheck lp proofFor) ⟨true,true,plus⟩ ⟨true,plus,minus⟩ = true := by decide +kernel
theorem check10x15 : overFrame (finalCheck lp proofFor) ⟨true,true,plus⟩ ⟨true,minus,gap⟩ = true := by decide +kernel
theorem check10x16 : overFrame (finalCheck lp proofFor) ⟨true,true,plus⟩ ⟨true,minus,plus⟩ = true := by decide +kernel
theorem check10x17 : overFrame (finalCheck lp proofFor) ⟨true,true,plus⟩ ⟨true,minus,minus⟩ = true := by decide +kernel
theorem part10 : ∀ j, overFrame (finalCheck lp proofFor) ⟨true,true,plus⟩ j = true := by
  rintro ⟨r,b,d⟩
  cases r <;> cases b <;> cases d
  · exact check10x0
  · exact check10x1
  · exact check10x2
  · exact check10x3
  · exact check10x4
  · exact check10x5
  · exact check10x6
  · exact check10x7
  · exact check10x8
  · exact check10x9
  · exact check10x10
  · exact check10x11
  · exact check10x12
  · exact check10x13
  · exact check10x14
  · exact check10x15
  · exact check10x16
  · exact check10x17
theorem check11x0 : overFrame (finalCheck lp proofFor) ⟨true,true,minus⟩ ⟨false,gap,gap⟩ = true := by decide +kernel
theorem check11x1 : overFrame (finalCheck lp proofFor) ⟨true,true,minus⟩ ⟨false,gap,plus⟩ = true := by decide +kernel
theorem check11x2 : overFrame (finalCheck lp proofFor) ⟨true,true,minus⟩ ⟨false,gap,minus⟩ = true := by decide +kernel
theorem check11x3 : overFrame (finalCheck lp proofFor) ⟨true,true,minus⟩ ⟨false,plus,gap⟩ = true := by decide +kernel
theorem check11x4 : overFrame (finalCheck lp proofFor) ⟨true,true,minus⟩ ⟨false,plus,plus⟩ = true := by decide +kernel
theorem check11x5 : overFrame (finalCheck lp proofFor) ⟨true,true,minus⟩ ⟨false,plus,minus⟩ = true := by decide +kernel
theorem check11x6 : overFrame (finalCheck lp proofFor) ⟨true,true,minus⟩ ⟨false,minus,gap⟩ = true := by decide +kernel
theorem check11x7 : overFrame (finalCheck lp proofFor) ⟨true,true,minus⟩ ⟨false,minus,plus⟩ = true := by decide +kernel
theorem check11x8 : overFrame (finalCheck lp proofFor) ⟨true,true,minus⟩ ⟨false,minus,minus⟩ = true := by decide +kernel
theorem check11x9 : overFrame (finalCheck lp proofFor) ⟨true,true,minus⟩ ⟨true,gap,gap⟩ = true := by decide +kernel
theorem check11x10 : overFrame (finalCheck lp proofFor) ⟨true,true,minus⟩ ⟨true,gap,plus⟩ = true := by decide +kernel
theorem check11x11 : overFrame (finalCheck lp proofFor) ⟨true,true,minus⟩ ⟨true,gap,minus⟩ = true := by decide +kernel
theorem check11x12 : overFrame (finalCheck lp proofFor) ⟨true,true,minus⟩ ⟨true,plus,gap⟩ = true := by decide +kernel
theorem check11x13 : overFrame (finalCheck lp proofFor) ⟨true,true,minus⟩ ⟨true,plus,plus⟩ = true := by decide +kernel
theorem check11x14 : overFrame (finalCheck lp proofFor) ⟨true,true,minus⟩ ⟨true,plus,minus⟩ = true := by decide +kernel
theorem check11x15 : overFrame (finalCheck lp proofFor) ⟨true,true,minus⟩ ⟨true,minus,gap⟩ = true := by decide +kernel
theorem check11x16 : overFrame (finalCheck lp proofFor) ⟨true,true,minus⟩ ⟨true,minus,plus⟩ = true := by decide +kernel
theorem check11x17 : overFrame (finalCheck lp proofFor) ⟨true,true,minus⟩ ⟨true,minus,minus⟩ = true := by decide +kernel
theorem part11 : ∀ j, overFrame (finalCheck lp proofFor) ⟨true,true,minus⟩ j = true := by
  rintro ⟨r,b,d⟩
  cases r <;> cases b <;> cases d
  · exact check11x0
  · exact check11x1
  · exact check11x2
  · exact check11x3
  · exact check11x4
  · exact check11x5
  · exact check11x6
  · exact check11x7
  · exact check11x8
  · exact check11x9
  · exact check11x10
  · exact check11x11
  · exact check11x12
  · exact check11x13
  · exact check11x14
  · exact check11x15
  · exact check11x16
  · exact check11x17
theorem numerical : Good lp := by
  apply assemble (a := proofFor) _ strict
  rintro ⟨p,q,a⟩
  cases p <;> cases q <;> cases a
  · exact part0
  · exact part1
  · exact part2
  · exact part3
  · exact part4
  · exact part5
  · exact part6
  · exact part7
  · exact part8
  · exact part9
  · exact part10
  · exact part11
end Moments.Fifth

end

noncomputable section
open Finset
namespace Moments

variable {V : Type*} [Fintype V]

open Arc
variable {G : Graph V} {x p : Weights V}

theorem exclude_small : Exclusion (7/20) (5/2) :=
  fun h hp => (Fifth.large h Fifth.numerical).not_ge hp

/-- Integral of nonadjacency, counting the diagonal, when every outgoing
    weight is at least one. The two sparse hypotheses are ambient inputs. -/
theorem weighted_missing {W : Type} [Fintype W] [Nonempty W] {D : Graph W}
    (o : Oriented D) (nt : ¬Triangle D)
    (f : Sparse D (7/20)) (r : Sparse (back D) (7/20))
    {w : Weights W} (hw : 0 ≤ w) (d : ∀ i, 1 ≤ step D w i) :
    5/2 < energy D w :=
  exclude_small.minimum (Fintype.card W) le_rfl o nt f r ⟨hw,d⟩


end Moments
end

/- 11. A separate four-position proof of the ambient 7 / 20 input -/

namespace Moments

namespace Bootstrap

open Arc

def weights : Arc → Arc → Arc → Nat × Nat :=
  (tabA (tabA (tabA ⟨22413,0⟩ ⟨0,0⟩ ⟨1299,0⟩) (tabA ⟨0,0⟩ ⟨0,0⟩ ⟨676455,0⟩) (tabA ⟨0,0⟩ ⟨0,0⟩ ⟨1206431,0⟩)) (tabA (tabA ⟨310949,6359⟩ ⟨0,964252⟩ ⟨582850,960720⟩) (tabA ⟨222808,393116⟩ ⟨0,5408⟩ ⟨339112,2238798⟩) (tabA ⟨1405848,491718⟩ ⟨0,0⟩ ⟨1141639,5412⟩)) (tabA (tabA ⟨1571320,0⟩ ⟨1206431,0⟩ ⟨2151119,0⟩) (tabA ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩) (tabA ⟨285125,0⟩ ⟨0,0⟩ ⟨1324011,0⟩)))

def r0 (j : Leaf) : Int := (tabA (tabA 2 1 7) (tabA 7 4 0) (tabA 1 6 4)) j.b j.d

def r1 (j : Leaf) : Int := (tabA (tabA 9 (-1) (-4)) (tabA (-6) 10 0) (tabA 1 (-5) 9)) j.b j.d

def r2 (j : Leaf) : Int := (tabA (tabA 31 12 (-52)) (tabA 34 (-48) 0) (tabA (-79) 24 41)) j.b j.d

def r3 (j : Leaf) : Int := (tabA (tabA (-216) (-210) (-180)) (tabA 113 252 0) (tabA (-118) 61 (-64))) j.b j.d

def r4 (j : Leaf) : Int := (tabA (tabA (-13) (-154) 62) (tabA 249 (-85) 0) (tabA 31 (-348) 94)) j.b j.d

def r5 (j : Leaf) : Int := (tabA (tabA 197 (-592) 52) (tabA (-136) (-212) 0) (tabA 127 244 55)) j.b j.d

def r6 (j : Leaf) : Int := (tabA (tabA (-363) 126 (-415)) (tabA 70 (-177) 0) (tabA 582 159 482)) j.b j.d

def r7 (j : Leaf) : Int := (tabA (tabA 659 98 (-517)) (tabA 548 81 0) (tabA 489 81 (-640))) j.b j.d

def blocks : List (Leaf → Int) := [r0, r1, r2, r3, r4, r5, r6, r7]

end Bootstrap

end Moments

namespace Moments.Bootstrap
open Arc

def square : Squares := fun s => if s.a = minus then blocks else []

def degree (s : Stem) (j : Leaf) := (weights s.a j.b j.d).1

def cut (s : Stem) (j : Leaf) :=
  if s.a = plus then (weights s.a j.b j.d).2 else 0

def oneMore : Q4 := fun s j k _ =>
  1 + (degree s j : Int) * (if k.b = plus then 13 else -7) +
    (cut s j : Int) * (cone2 k.b k.d - 7)

def whole : Q4 := fun s j k m =>
  oneMore s j k m + 20 * gram square ⟨false,false,s.a⟩ ⟨false,j.b,j.d⟩ ⟨false,k.b,k.d⟩

theorem whole_eq : whole = (fun s j k m => oneMore s j k m + 20 * gram square s j k) := by
  funext s j k m
  obtain ⟨p,q,a⟩ := s
  cases a <;> rfl

def check (a : Arc) : Bool :=
  allA fun b => allA fun d => allA fun e => allA fun f => allA fun m =>
    let s : Stem := ⟨false,false,a⟩
    let j : Leaf := ⟨false,b,d⟩
    let k : Leaf := ⟨false,e,f⟩
    !valid4 s j k m || decide (sym4 whole s j k m ≤ 0)

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

theorem pass : ∀ a, check a = true := by
  intro a
  cases a <;> decide +kernel

theorem safe : Negative4 whole := by
  rintro ⟨p,q,a⟩ ⟨r,b,d⟩ ⟨u,e,f⟩ m hv
  have t := allA_spec (allA_spec (allA_spec (allA_spec (allA_spec (pass a) b) d) e) f) m
  have h0 : valid4 ⟨false,false,a⟩ ⟨false,b,d⟩ ⟨false,e,f⟩ m = true := hv
  have h : sym4 whole ⟨false,false,a⟩ ⟨false,b,d⟩ ⟨false,e,f⟩ m ≤ 0 := by
    simpa [h0] using t
  exact h


end Moments.Bootstrap

noncomputable section
open Finset
namespace Moments

variable {V : Type*} [Fintype V]

open Arc

def suppCount (x : Weights V) : ℕ := by
  classical
  exact (univ.filter (fun i => 0 < x i)).card

theorem supp_lt {x : Weights V} {U : V → Prop} {a : V} (ha : 0 < x a) (hu : ¬ U a) :
    suppCount (restrict x U) < suppCount x := by
  classical
  apply card_lt_card
  constructor
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,((restrict_pos U j).mp (mem_filter.mp hj).2).2⟩
  · intro h
    have hx := h (mem_filter.mpr ⟨mem_univ a,ha⟩)
    exact hu ((restrict_pos U a).mp (mem_filter.mp hx).2).1

namespace Bootstrap

variable {G : Graph V} {x : Weights V}

structure Witness (G : Graph V) (x : Weights V) : Prop where
  orient : Oriented G
  free : ¬Triangle G
  nn : 0 ≤ x
  nonempty : ∃ i, 0 < x i
  dense : ∀ i, 0 < x i → 7/20 * total x ≤ step G x i
  smaller : ∀ w, suppCount w < suppCount x → 0 ≤ w → (∃ i, 0 < w i) →
    ∃ i, 0 < w i ∧ step G w i ≤ 7/20 * total w

theorem Witness.cut_bound (h : Witness G x) (a b : V) (ha : 0 < x a)
    (hb : 0 < x b) (e : G a b) : 7 * total x ≤ out2 G x a b := by
  let U := core2 G a b
  let R := rest2 G a b
  have v : 7/20 * total x ≤ total (restrict x R) + 7/20 * total (restrict x U) := by
    by_cases q : ∃ i, 0 < restrict x U i
    · have small := supp_lt (U := U) ha (fun r => h.orient.loopless a r.1)
      obtain ⟨j,hj,load⟩ := h.smaller _ small (restrict_nn h.nn _) q
      obtain ⟨⟨aj,bj⟩,xj⟩ := (restrict_pos U j).mp hj
      have lim := step_split G h.nn U R j (by
        intro i ji
        by_cases hi : U i
        · exact Or.inl hi
        exact Or.inr ⟨fun z => h.free ⟨a,j,i,aj,ji,z⟩,fun z => h.free ⟨b,j,i,bj,ji,z⟩,hi⟩)
      linarith [h.dense j xj]
    · push Not at q
      have hz : restrict x U = 0 := le_antisymm q (restrict_nn h.nn U)
      have lim := step_split G h.nn U R b (by
        intro i bi
        by_cases hi : U i
        · exact Or.inl hi
        exact Or.inr ⟨fun z => h.free ⟨a,b,i,e,bi,z⟩,h.orient.asymm bi,hi⟩)
      rw [hz] at lim ⊢
      have z1 : step G 0 b = 0 := by simp [step]
      have z2 : total (0 : Weights V) = 0 := by simp [total]
      linarith [h.dense b hb]
  have eq : out2 G x a b = 20 * total (restrict x R) + 7 * total (restrict x U) := by
    unfold out2 pair total restrict
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [cone2_eval h.orient]
    unfold R U
    ring
  linarith

theorem Witness.mass_pos (h : Witness G x) : 0 < total x :=
  let ⟨i,hi⟩ := h.nonempty
  sum_pos' (fun j _ => h.nn j) ⟨i,mem_univ i,hi⟩

omit [Fintype V] in
theorem untyped {x : Weights V} {a : Draw V} (h : 0 < mass x 0 a) : 0 < x a.2 := by
  by_cases e : a.1 = true
  · simp [mass,e] at h
  · simpa [mass,e] using h

theorem integral (G : Graph V) (x : Weights V) (a b c : Draw V) :
    pair (mass x 0) (fun d => eval4 G oneMore a b c d) =
      total x + (degree (stem G a b) (leaf G a b c) : ℝ) *
        (20 * step G x a.2 - 7 * total x) +
      (cut (stem G a b) (leaf G a b c) : ℝ) * (out2 G x a.2 b.2 - 7 * total x) := by
  rw [split_types]
  have z : (∑ i, (0 : Weights V) i * eval4 G oneMore a b c (true,i)) = 0 := by simp
  rw [z,add_zero]
  unfold total out2 step pair
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change x i * ((1 + (degree (stem G a b) (leaf G a b c) : Int) *
    (if edge G a.2 i = plus then 13 else -7) + (cut (stem G a b) (leaf G a b c) : Int) *
    (cone2 (edge G a.2 i) (edge G b.2 i) - 7) : Int) : ℝ) = _
  by_cases q : G a.2 i
  · have e := edge_plus.mpr q
    rw [ite_eq_left e,bit_of_true q]
    push_cast
    ring
  · have e : edge G a.2 i ≠ plus := mt edge_plus.mp q
    rw [ite_eq_right e,bit_of_false q]
    push_cast
    ring

theorem Witness.conditional (h : Witness G x)
    (a b c : Draw V) (ha : 0 < mass x 0 a) (hb : 0 < mass x 0 b) :
    total x ≤ pair (mass x 0) (fun d => eval4 G oneMore a b c d) := by
  rw [integral]
  apply le_trans (le_add_of_nonneg_right (mul_nonneg (show (0:ℝ) ≤ degree (stem G a b) (leaf G a b c) by positivity)
    (show 0 ≤ 20 * step G x a.2 - 7 * total x by linarith [h.dense a.2 (untyped ha)])))
  apply le_add_of_nonneg_right
  by_cases e : G a.2 b.2
  · exact mul_nonneg (by positivity)
      (sub_nonneg.mpr (h.cut_bound _ _ (untyped ha) (untyped hb) e))
  · simp [cut,stem,edge_plus,e]

end Bootstrap

end Moments
end

noncomputable section
open Finset
namespace Moments

variable {V : Type*} [Fintype V]

theorem expect_pos' {w : Weights V} (hw : 0 ≤ w) (hn : ∃ i, 0 < w i)
    (x : Weights V) (h : ∀ i, 0 < w i → 0 < x i) : 0 < pair w x := by
  obtain ⟨i,hi⟩ := hn
  apply sum_pos' _ ⟨i,mem_univ i,mul_pos hi (h i hi)⟩
  intro j _
  rcases (show 0 ≤ w j from hw j).eq_or_lt with e|a
  · rw [← e,zero_mul]
  · exact (mul_pos a (h j a)).le

namespace Bootstrap

variable {G : Graph V} {x : Weights V}

theorem Witness.impossible (h : Witness G x) : False := by
  have hw : 0 ≤ mass x 0 := mass_nn h.nn le_rfl
  have hn : ∃ i, 0 < mass x 0 i := by
    obtain ⟨i,hi⟩ := h.nonempty
    exact ⟨(false,i),hi⟩
  have a : 0 < avg4 G (mass x 0) oneMore := by
    apply expect_pos' hw hn
    intro a ha
    apply expect_pos' hw hn
    intro b hb
    apply expect_pos' hw hn
    intro c _
    exact h.mass_pos.trans_le (h.conditional a b c ha hb)
  have b : 0 ≤ avg4 G (mass x 0) (fun s j k _ => 20 * gram square s j k) := by
    apply expect_ge hw
    intro a _
    apply expect_ge hw
    intro b _
    simp only [eval4,Int.cast_mul,expect_const]
    exact mul_nonneg (by norm_num)
      (rows_nonnegative _ (leaf G a b) (square (stem G a b)))
  have e := avg4_nonpos h.orient h.free hw safe
  rw [whole_eq,avg4_add] at e
  exact (not_lt.mpr e) (add_pos_of_pos_of_nonneg a b)

theorem prior (o : Oriented G) (nt : ¬ Triangle G) : Sparse G (7/20) := by
  suffices ∀ n : ℕ, ∀ w : Weights V, suppCount w < n → 0 ≤ w → (∃ i, 0 < w i) →
      ∃ i, 0 < w i ∧ step G w i ≤ 7/20 * total w from
    fun w => this _ w (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun w h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro w bound hw hn
    by_contra! hd
    exact (show Witness G w from ⟨o,nt,hw,hn,fun i hi => (hd i hi).le,
      fun y hy => ih y (hy.trans_le (Nat.lt_succ_iff.mp bound))⟩).impossible


end Bootstrap

end Moments
end

/- 12. Rescaling and removing diagonal pairs -/

noncomputable section
open Finset
namespace Moments

variable {V : Type*} [Fintype V]

namespace Weighted

variable {W : Type} [Fintype W] {D : Graph W} {w : Weights W}

theorem rescale (D : Graph W) (w : Weights W) (r : ℝ) :
    energy D (fun i => r * w i) = r^2 * energy D w := by
  unfold energy pair
  simp only [step_scale,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- A weighted count of ordered nonadjacent pairs, with each diagonal pair
    counted once. This theorem has no external degree bound as a hypothesis. -/
theorem strict [Nonempty W] (o : Oriented D) (nt : ¬ Triangle D)
    (hw : 0 ≤ w) {d : ℝ} (hd : 0 < d) (h : ∀ i, d ≤ step D w i) :
    5/2 * d^2 < energy D w := by
  have norm (i) : 1 ≤ step D (fun j => d⁻¹ * w j) i := by
    rw [step_scale,inv_mul_eq_div]
    exact (one_le_div hd).mpr (h i)
  have lim := weighted_missing o nt (Bootstrap.prior o nt)
    (Bootstrap.prior o.reverse (mt Triangle.reverse nt))
    (fun i => mul_nonneg (inv_nonneg.mpr hd.le) (hw i)) norm
  rw [rescale,inv_pow,inv_mul_eq_div] at lim
  exact (lt_div_iff₀ (sq_pos_of_pos hd)).mp lim

theorem bound [Nonempty W] (o : Oriented D) (nt : ¬ Triangle D)
    (hw : 0 ≤ w) {d : ℝ} (hd : 0 ≤ d) (h : ∀ i, d ≤ step D w i) :
    5/2 * d^2 ≤ energy D w := by
  rcases hd.eq_or_lt with e|a
  · rw [← e]
    simpa [energy] using pair_nonneg hw (step_nonneg (blank D) hw)
  · exact (strict o nt hw a h).le

end Weighted

def holes (G : Graph V) : Graph V := fun i j => i ≠ j ∧ blank G i j
def missing (G : Graph V) (x : Weights V) : ℝ := pair x (step (holes G) x)

def expand (G : Graph V) (m : ℕ) : Graph (V × Fin m) :=
  fun i j => G i.1 j.1 ∨ (i.1 = j.1 ∧ i.2 < j.2)
def copies (x : Weights V) (m : ℕ) : Weights (V × Fin m) := fun i => x i.1

variable {G : Graph V} {m : ℕ}

omit [Fintype V] in
theorem Oriented.expand (o : Oriented G) (m : ℕ) : Oriented (Moments.expand G m) := by
  constructor
  rintro ⟨i,x⟩ ⟨j,y⟩
  simp only [Moments.expand]
  rintro (e|⟨e,h⟩) (f|⟨f,k⟩)
  · exact o.asymm e f
  · subst i; exact o.loopless j e
  · subst i; exact o.loopless j f
  · exact h.not_ge k.le

omit [Fintype V] in
theorem expand_free (o : Oriented G) (nt : ¬Triangle G) (m : ℕ) :
    ¬ Triangle (expand G m) := by
  rintro ⟨⟨i,x⟩,⟨j,y⟩,⟨k,z⟩,a,b,c⟩
  simp only [expand] at a b c
  rcases a with a|⟨rfl,xy⟩ <;> rcases b with b|⟨rfl,yz⟩ <;>
    rcases c with c|⟨e,zx⟩
  · exact nt ⟨_,_,_,a,b,c⟩
  · rw [e] at b; exact o.asymm a b
  · exact o.asymm a c
  · rw [e] at a; exact o.loopless _ a
  · exact o.asymm b c
  · rw [e] at b; exact o.loopless _ b
  · exact o.loopless _ c
  · exact (xy.trans yz).not_ge zx.le

theorem expand_degree {x : Weights V} (hx : 0 ≤ x) (G : Graph V) (a : V × Fin m) :
    m * step G x a.1 ≤ step (expand G m) (copies x m) a := by
  unfold step
  rw [Fintype.sum_prod_type,mul_sum]
  apply sum_le_sum
  intro j _
  have e : (m:ℝ) * (bit (G a.1 j) * x j) =
      ∑ _ : Fin m, bit (G a.1 j) * x j := by simp
  rw [e]
  apply sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_right (bit_mono (fun h => Or.inl h)) (hx j)

omit [Fintype V] in
theorem expand_blank (o : Oriented G) (i j : V) (a b : Fin m) :
    bit (blank (expand G m) (i,a) (j,b)) =
      bit (holes G i j) + bit (i = j) * bit (a = b) := by
  by_cases e : i = j
  · subst j
    rcases lt_trichotomy a b with l|l|l
    · simp [holes,blank,expand,l,l.ne]
    · subst b; simp [holes,blank,expand,o.loopless i]
    · simp [holes,blank,expand,l,l.ne']
  · simp [holes,blank,expand,e,Ne.symm e]

theorem expand_energy (o : Oriented G) (x : Weights V) (m : ℕ) :
    energy (expand G m) (copies x m) =
      (m:ℝ)^2 * missing G x + m * pair x x := by
  classical
  have a (i : V) (u : Fin m) :
      step (blank (expand G m)) (copies x m) (i,u) =
      (m:ℝ) * step (holes G) x i + x i := by
    unfold step
    rw [Fintype.sum_prod_type]
    simp_rw [expand_blank o]
    simp [copies,add_mul,sum_add_distrib,bit,ite_mul,mul_sum]
  unfold energy missing pair
  rw [Fintype.sum_prod_type]
  simp_rw [a]
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp [copies]; ring

/-- Ordered missing pairs with the diagonal omitted. The proof replaces
    every vertex by a transitive tournament and sends its size to infinity. -/
theorem off_diagonal {W : Type} [Fintype W] [Nonempty W] {D : Graph W}
    (o : Oriented D) (nt : ¬Triangle D)
    {w : Weights W} (hw : 0 ≤ w) {d : ℝ} (hd : 0 ≤ d) (h : ∀ i, d ≤ step D w i) :
    5/2 * d^2 ≤ missing D w := by
  by_contra! bad
  let gap := 5/2 * d^2 - missing D w
  have hg : 0 < gap := sub_pos.mpr bad
  obtain ⟨k,hk⟩ := exists_nat_gt (pair w w / gap)
  let m := k+1
  have hm : (0:ℝ) < m := by unfold m; positivity
  have hm' : pair w w < (m:ℝ) * gap := by
    apply (div_lt_iff₀ hg).mp
    exact hk.trans (by unfold m; push_cast; linarith)
  have e : 5/2 * ((m:ℝ)*d)^2 ≤ energy (expand D m) (copies w m) := by
    have hm0 : NeZero m := ⟨Nat.succ_ne_zero _⟩
    exact Weighted.bound (o.expand m) (expand_free o nt m) (fun i => hw i.1)
      (mul_nonneg hm.le hd) (fun i =>
        (mul_le_mul_of_nonneg_left (h _) hm.le).trans (expand_degree hw D i))
  rw [expand_energy o] at e
  have f := mul_lt_mul_of_pos_left hm' hm
  unfold gap at f
  linarith only [e,f]


end Moments
end

end

/- Axiom reports -/
#print axioms Moments.Minimum.multipliers
#print axioms Moments.System.reverse_bound
#print axioms Moments.Exclusion.minimum
#print axioms Moments.Fifth.assemble
#print axioms Moments.Fifth.avg_sym
#print axioms Moments.Fifth.entry_bound
#print axioms Moments.Fifth.nonnegative
#print axioms Moments.Fifth.root_negative
#print axioms Moments.Fifth.large
#print axioms Moments.Fifth.numerical
#print axioms Moments.weighted_missing
#print axioms Moments.Bootstrap.safe
#print axioms Moments.Bootstrap.prior
#print axioms Moments.Weighted.strict
#print axioms Moments.Weighted.bound
#print axioms Moments.off_diagonal
