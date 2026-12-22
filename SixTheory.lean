module

public import FiveHalves

/-
Weighted missing pairs and directed triangles
Reduction of a minimum outdegree bound to finite integer inequalities.
The proof uses Moments.Weighted.bound from FiveHalves.

The covering argument works for arbitrary permutation hints. The analytic
argument works for arbitrary coefficients of the prescribed types.
-/

@[expose] public section
set_option autoImplicit false

/- 1. Obtaining a constant outdegree with a minimal colouring -/

noncomputable section
namespace Moments.Six
open Finset
variable {V : Type} [Fintype V]

/-- Split each vertex according to one binary choice per source colour.
    A clone accepts all arcs from colour i precisely when its i-th bit is set. -/
def coin (r : Weights V) (i : V) (a : Bool) : ℝ :=
  if a then r i else 1 - r i

def law (r : Weights V) (f : V → Bool) : ℝ := ∏ i, coin r i (f i)

def keep (G : Graph V) : Graph (V × (V → Bool)) :=
  fun u v => G u.1 v.1 ∧ v.2 u.1 = true

def splitMass (x r : Weights V) : Weights (V × (V → Bool)) :=
  fun v => x v.1 * law r v.2

theorem law_nn {r : Weights V} (h : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (f : V → Bool) :
    0 ≤ law r f := by
  apply prod_nonneg
  intro i _
  unfold coin
  split
  · exact (h _).1
  · exact sub_nonneg.mpr (h _).2

omit [Fintype V] in
theorem coin_sum (r : Weights V) (i : V) : ∑ a, coin r i a = 1 := by
  simp [coin]

variable [DecidableEq V]

theorem law_total (r : Weights V) : ∑ f, law r f = 1 := by
  unfold law
  rw [← Fintype.prod_sum (κ := fun _ : V => Bool) (coin r)]
  simp only [coin_sum,prod_const_one]

theorem law_marginal (r : Weights V) (i : V) :
    ∑ f, bit (f i = true) * law r f = r i := by
  let test (j : V) (a : Bool) := if i = j then bit (a = true) else (1:ℝ)
  have t (j : V) :
      (∑ a, test j a * coin r j a) = if i = j then r j else 1 := by
    by_cases e : i = j
    · simp [test,e,bit,coin]
    · simp [test,e,coin]
  have p (f : V → Bool) : (∏ j, test j (f j)) = bit (f i = true) :=
    Fintype.prod_ite_eq i (fun j => bit (f j = true))
  calc
    _ = ∑ f : V → Bool, ∏ j, test j (f j) * coin r j (f j) := by
      apply sum_congr rfl
      intro f _
      rw [prod_mul_distrib,p]; rfl
    _ = ∏ j, ∑ a, test j a * coin r j a :=
      (Fintype.prod_sum (κ := fun _ : V => Bool) (fun j a => test j a * coin r j a)).symm
    _ = _ := by simp_rw [t]; exact Fintype.prod_ite_eq i r

theorem split_total (x r : Weights V) : total (splitMass x r) = total x := by
  unfold total
  rw [Fintype.sum_prod_type]
  simp [splitMass,← mul_sum,law_total]

theorem keep_step (G : Graph V) (x r : Weights V) (u : V × (V → Bool)) :
    step (keep G) (splitMass x r) u = r u.1 * step G x u.1 := by
  unfold step
  rw [Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases e : G u.1 j
  · simp only [keep,splitMass,e,true_and,bit_of_true,one_mul]
    rw [← law_marginal r u.1,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  · simp [keep,e]

omit [Fintype V] [DecidableEq V] in
theorem keep_oriented {G : Graph V} (o : Oriented G) : Oriented (keep G) :=
  ⟨fun _ _ h g => o.asymm h.1 g.1⟩

omit [Fintype V] [DecidableEq V] in
theorem keep_free {G : Graph V} (nt : ¬ Triangle G) : ¬ Triangle (keep G) :=
  fun ⟨i,j,k,a,b,c⟩ => nt ⟨i.1,j.1,k.1,a.1,b.1,c.1⟩

end Moments.Six
end

noncomputable section
namespace Moments.Six
open Finset
variable {V : Type} [Fintype V]

structure Regular (G : Graph V) (x : Weights V) (c : ℝ) : Prop where
  orient : Oriented G
  free : ¬Triangle G
  nn : 0 ≤ x
  unit : total x = 1
  rows : ∀ i, step G x i = c

structure Minimal (G : Graph V) (x : Weights V) (c : ℝ) : Prop extends Regular G x c where
  proper : ∀ (a : V) (U : V → Prop), (∀ i, U i → G a i) → 0 < total (restrict x U) →
    ∃ j, U j ∧ step G (restrict x U) j < c * total (restrict x U)

def Impossible (c : ℝ) : Prop := ∀ {W : Type} [Fintype W] {D : Graph W} {z : Weights W},
  Minimal D z c → False

variable {G : Graph V} {x : Weights V} {c : ℝ}

/-- Split targets independently at each source and retain exactly the prescribed total. -/
theorem regularize [DecidableEq V] (o : Oriented G) (nt : ¬Triangle G)
    (hx : 0 ≤ x) (norm : total x = 1) (hc : 0 < c) (rows : ∀ i, c ≤ step G x i) :
    ∃ z, Regular (keep G) z c := by
  let r (i) := c / step G x i
  have pos (i) := hc.trans_le (rows i)
  have hh (i) : 0 ≤ r i ∧ r i ≤ 1 :=
    ⟨div_nonneg hc.le (pos i).le,(div_le_one (pos i)).mpr (rows i)⟩
  refine ⟨splitMass x r,keep_oriented o,keep_free nt,
    (fun i => mul_nonneg (hx _) (law_nn hh _)),(split_total x r).trans norm,?_⟩
  intro i
  rw [keep_step]
  exact div_mul_cancel₀ _ (pos _).ne'

def Forbidden (c : ℝ) (n : ℕ) : Prop :=
  ∀ {W Q : Type} [Fintype W] [Fintype Q] {D : Graph W} {z : Weights W}
    (col : W → Q), Fintype.card Q ≤ n → (∀ i j, D i j → col i ≠ col j) →
    Oriented D → ¬Triangle D → 0 ≤ z → total z = 1 → (∀ i, c ≤ step D z i) → False

theorem smaller {n : ℕ} (ih : Forbidden c n) {Q : Type} [Fintype Q] (col : V → Q)
    (hn : Fintype.card Q ≤ n+1) (ok : ∀ i j, G i j → col i ≠ col j)
    (r : Regular G x c) : Minimal G x c := by
  classical
  refine ⟨r,?_⟩
  intro a U hu hpos
  by_contra! bad
  let z := restrict x U
  let H := {i // U i}
  let C := {t : Q // t ≠ col a}
  let f : H → C := fun i => ⟨col i, Ne.symm (ok _ _ (hu _ i.property))⟩
  have sz : Fintype.card C < Fintype.card Q :=
    Fintype.card_subtype_lt (x := col a) (not_not.mpr rfl)
  have hz : ∀ i, ¬U i → z i = 0 := fun i hi => by simp [z,restrict,hi]
  let y : Weights H := fun i => (total z)⁻¹ * z i
  have ny : 0 ≤ y := fun i => mul_nonneg (inv_nonneg.mpr hpos.le) (restrict_nn r.nn U i.val)
  have norm : total y = 1 := by
    change (∑ i : {i // U i}, (total z)⁻¹ * z i) = 1
    rw [← mul_sum,sum_sub_zero U z hz]
    exact inv_mul_cancel₀ hpos.ne'
  have lo (i : H) : c ≤ step (induced G U) y i := by
    unfold y
    rw [step_scale,step_sub_zero G U z hz,inv_mul_eq_div]
    exact (le_div_iff₀ hpos).mpr (bad i i.property)
  exact ih f (by omega) (fun i j e => fun q => ok _ _ e (congrArg Subtype.val q))
    (r.orient.induce U) (mt Triangle.lift r.free) ny norm lo

theorem forbid (hn : Impossible c) (hc : 0 < c) (n : ℕ) : Forbidden c n := by
  classical
  induction n with
  | zero =>
    intro W Q _ _ D z col hcard _ _ _ _ ht _
    have h : Nonempty W := by
      by_contra! e
      simp [total] at ht
    obtain ⟨i⟩ := h
    exact (Fintype.card_pos_iff.mpr ⟨col i⟩).not_ge hcard
  | succ n ih =>
    intro W Q _ _ D z col hcard ok o nt hx ht low
    obtain ⟨y,r⟩ := regularize o nt hx ht hc low
    exact hn (smaller ih (fun i => col i.1) hcard (fun _ _ e => ok _ _ e.1) r)

theorem Impossible.degree (hn : Impossible c) (hc : 0 < c)
    (o : Oriented G) (nt : ¬Triangle G) (hx : 0 ≤ x) (norm : total x = 1) :
    ∃ i, step G x i < c := by
  by_contra! low
  exact forbid hn hc _ (D := G) (z := x) id le_rfl (fun i j e a => o.loopless i ((show j = i from a.symm) ▸ e)) o nt hx norm low

end Moments.Six
end

/- 2. The linear and quadratic region inequalities -/

noncomputable section
namespace Moments.Six
open Finset
variable {V : Type} [Fintype V]

/-- Every vertex of U, and at least one witness, sends only to U or R.
    The set U is contained in one outgoing neighbourhood. -/
structure Region (G : Graph V) (U R : V → Prop) : Prop where
  cover : ∃ a, ∀ i, U i → G a i
  blocked : ∀ i, U i → ∀ j, G i j → U j ∨ R j
  witness : ∃ i, ∀ j, G i j → U j ∨ R j

variable {G : Graph V} {x : Weights V} {c b : ℝ} {U R : V → Prop}

theorem Region.zero (s : Region G U R) (m : Regular G x c)
    (hz : restrict x U = 0) : c ≤ total (restrict x R) := by
  obtain ⟨j,hj⟩ := s.witness
  have e := step_split G m.nn U R j hj
  simpa [m.rows,hz,show step G 0 j = 0 by simp [step]] using e

theorem Region.linear (s : Region G U R) (m : Minimal G x c) (h : c ≤ b) :
    c ≤ total (restrict x R) + b * total (restrict x U) := by
  have nx := restrict_nn m.nn U
  by_cases e : ∃ j, 0 < restrict x U j
  · obtain ⟨a,ha⟩ := s.cover
    have pos : 0 < total (restrict x U) :=
      sum_pos' (fun i _ => nx i) (by obtain ⟨i,hi⟩ := e; exact ⟨i,mem_univ i,hi⟩)
    obtain ⟨j,hj,d⟩ := m.proper a U ha pos
    linarith only [m.rows j,step_split G m.nn U R j (s.blocked j hj),d,
      mul_le_mul_of_nonneg_right h pos.le]
  · push Not at e
    have z : restrict x U = 0 := le_antisymm e nx
    rw [z]
    simpa [total] using s.zero m.toRegular z

theorem Region.quadratic (s : Region G U R) (m : Regular G x c) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ (2/5 : ℝ) * energy G (restrict x U) + 2*r*(total (restrict x R)-c) + r^2 := by
  classical
  have nx := restrict_nn m.nn U
  have nn : 0 ≤ energy G (restrict x U) :=
    pair_nonneg nx (step_nonneg (blank G) nx)
  by_cases h : c ≤ total (restrict x R)
  · exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) nn)
      (mul_nonneg (by positivity) (sub_nonneg.mpr h))) (sq_nonneg _)
  have ne : Nonempty {i // U i} := by
    by_contra! bad
    have hz : restrict x U = 0 := by
      funext i
      have f : ¬ U i := fun p => isEmptyElim (⟨i,p⟩ : {j // U j})
      simp [restrict,f]
    exact h (s.zero m hz)
  have hz : ∀ i, ¬ U i → restrict x U i = 0 := fun i hi => by simp [restrict,hi]
  have d (i : {i // U i}) : c - total (restrict x R) ≤
      step (induced G U) (fun j => restrict x U j) i := by
    rw [step_sub_zero _ _ _ hz]
    linarith only [step_split G m.nn U R i.val (s.blocked i.val i.property),m.rows i.val]
  have q := Weighted.bound (m.orient.induce U) (mt Triangle.lift m.free)
    (fun i => nx i.val) (sub_nonneg.mpr (lt_of_not_ge h).le) d
  rw [energy_sub_zero G U (restrict x U) hz] at q
  linarith only [q,sq_nonneg (c - total (restrict x R) - r)]

def core (G : Graph V) (S : V → Prop) (i : V) : Prop := ∀ a, S a → G a i
def rest (G : Graph V) (S : V → Prop) (i : V) : Prop :=
  (∀ a, S a → ¬ G i a) ∧ ¬ core G S i

omit [Fintype V] in
theorem region_of_witness (o : Oriented G) (nt : ¬Triangle G) (S : V → Prop)
    (he : ∃ a, S a) (hw : ∃ j, ∀ a, S a → a = j ∨ G a j) :
    Region G (core G S) (rest G S) := by
  obtain ⟨a,ha⟩ := he
  obtain ⟨j,hj⟩ := hw
  refine ⟨⟨a,fun i hi => hi a ha⟩,?_,⟨j,?_⟩⟩
  · intro v hv u e
    by_cases p : core G S u
    · exact Or.inl p
    exact Or.inr ⟨fun k hk z => nt ⟨k,v,u,hv k hk,e,z⟩,p⟩
  · intro u e
    by_cases p : core G S u
    · exact Or.inl p
    refine Or.inr ⟨?_,p⟩
    intro k hk z
    rcases hj k hk with rfl|d
    · exact o.asymm e z
    · exact nt ⟨k,j,u,d,e,z⟩

end Moments.Six
end

/- 3. Directed patterns, rotations and expectations -/

namespace Moments.Six
open Arc

structure W3 where
  a : Arc
  b : Arc
  c : Arc
  deriving Repr

def W3.ok (w : W3) : Bool :=
  cycleOK w.a w.b w.c

structure W4 where
  p : W3
  d : Arc
  e : Arc
  f : Arc
  deriving Repr

def W4.ok (w : W4) : Bool :=
  w.p.ok &&
  cycleOK w.p.a w.d w.e &&
  cycleOK w.p.b w.d w.f &&
  cycleOK w.p.c w.e w.f

structure W5 where
  p : W4
  g : Arc
  h : Arc
  i : Arc
  j : Arc
  deriving Repr

def W5.ok (w : W5) : Bool :=
  w.p.ok &&
  cycleOK w.p.p.a w.g w.h &&
  cycleOK w.p.p.b w.g w.i &&
  cycleOK w.p.d w.g w.j &&
  cycleOK w.p.p.c w.h w.i &&
  cycleOK w.p.e w.h w.j &&
  cycleOK w.p.f w.i w.j

structure W6 where
  p : W5
  k : Arc
  l : Arc
  m : Arc
  n : Arc
  o : Arc
  deriving Repr

def W6.ok (w : W6) : Bool :=
  w.p.ok &&
  cycleOK w.p.p.p.a w.k w.l &&
  cycleOK w.p.p.p.b w.k w.m &&
  cycleOK w.p.p.d w.k w.n &&
  cycleOK w.p.g w.k w.o &&
  cycleOK w.p.p.p.c w.l w.m &&
  cycleOK w.p.p.e w.l w.n &&
  cycleOK w.p.h w.l w.o &&
  cycleOK w.p.p.f w.m w.n &&
  cycleOK w.p.i w.m w.o &&
  cycleOK w.p.j w.n w.o

abbrev Score := W6 → Int

def x2 (w : W6) : W6 :=
  ⟨⟨⟨⟨w.p.p.p.a.flip, w.p.p.p.c, w.p.p.p.b⟩, w.p.p.e, w.p.p.d, w.p.p.f⟩, w.p.h, w.p.g, w.p.i, w.p.j⟩, w.l, w.k, w.m, w.n, w.o⟩

def x3 (w : W6) : W6 :=
  ⟨⟨⟨⟨w.p.p.p.c, w.p.p.p.a.flip, w.p.p.p.b.flip⟩, w.p.p.e, w.p.p.f, w.p.p.d⟩, w.p.h, w.p.i, w.p.g, w.p.j⟩, w.l, w.m, w.k, w.n, w.o⟩

def x4 (w : W6) : W6 :=
  ⟨⟨⟨⟨w.p.p.p.c, w.p.p.e, w.p.p.f⟩, w.p.p.p.a.flip, w.p.p.p.b.flip, w.p.p.d.flip⟩, w.p.h, w.p.i, w.p.j, w.p.g⟩, w.l, w.m, w.n, w.k, w.o⟩

def x5 (w : W6) : W6 :=
  ⟨⟨⟨⟨w.p.p.p.c, w.p.p.e, w.p.p.f⟩, w.p.h, w.p.i, w.p.j⟩, w.p.p.p.a.flip, w.p.p.p.b.flip, w.p.p.d.flip, w.p.g.flip⟩, w.l, w.m, w.n, w.o, w.k⟩

def x6 (w : W6) : W6 :=
  ⟨⟨⟨⟨w.p.p.p.c, w.p.p.e, w.p.p.f⟩, w.p.h, w.p.i, w.p.j⟩, w.l, w.m, w.n, w.o⟩, w.p.p.p.a.flip, w.p.p.p.b.flip, w.p.p.d.flip, w.p.g.flip, w.k.flip⟩

def S1 (f : Score) : Score := f

def S2 (f : Score) : Score := fun w =>
  S1 f w +
  S1 f (x2 w)

def S3 (f : Score) : Score := fun w =>
  S2 f w +
  S2 f (x3 w) +
  S2 f (x3 (x3 w))

def S4 (f : Score) : Score := fun w =>
  S3 f w +
  S3 f (x4 w) +
  S3 f (x4 (x4 w)) +
  S3 f (x4 (x4 (x4 w)))

def S5 (f : Score) : Score := fun w =>
  S4 f w +
  S4 f (x5 w) +
  S4 f (x5 (x5 w)) +
  S4 f (x5 (x5 (x5 w))) +
  S4 f (x5 (x5 (x5 (x5 w))))

def S6 (f : Score) : Score := fun w =>
  S5 f w +
  S5 f (x6 w) +
  S5 f (x6 (x6 w)) +
  S5 f (x6 (x6 (x6 w))) +
  S5 f (x6 (x6 (x6 (x6 w)))) +
  S5 f (x6 (x6 (x6 (x6 (x6 w)))))

def Negative (f : Score) : Prop := ∀ w, w.ok = true → S6 f w < 0

theorem flip_flip (a : Arc) : a.flip.flip = a := by cases a <;> rfl

end Moments.Six

namespace Moments.Six
open Arc

theorem turn2x2 (f : Score) (w : W6) : S2 f (x2 w) = S2 f w := by
  have h1 : (x2 (x2 w)) = w := by
    simp only [x2,flip_flip]
  unfold S2
  rw [h1]
  ac_rfl

theorem turn3x2 (f : Score) (w : W6) : S3 f (x2 w) = S3 f w := by
  have h1 : (x3 (x2 w)) = (x2 (x3 (x3 w))) := by
    simp only [x2,x3,flip_flip]
  have h2 : (x3 (x3 (x2 w))) = (x2 (x3 w)) := by
    simp only [x2,x3,flip_flip]
  unfold S3
  rw [h2]
  rw [h1]
  simp only [turn2x2]
  ac_rfl

theorem turn3x3 (f : Score) (w : W6) : S3 f (x3 w) = S3 f w := by
  have h2 : (x3 (x3 (x3 w))) = w := by
    simp only [x3,flip_flip]
  unfold S3
  rw [h2]
  ac_rfl

theorem turn4x2 (f : Score) (w : W6) : S4 f (x2 w) = S4 f w := by
  have h1 : (x4 (x2 w)) = (x3 (x3 (x4 (x4 w)))) := by
    simp only [x2,x3,x4,flip_flip]
  have h2 : (x4 (x4 (x2 w))) = (x3 (x4 w)) := by
    simp only [x2,x3,x4,flip_flip]
  have h3 : (x4 (x4 (x4 (x2 w)))) = (x3 (x2 (x4 (x4 (x4 w))))) := by
    simp only [x2,x3,x4,flip_flip]
  unfold S4
  rw [h3]
  rw [h2]
  rw [h1]
  simp only [turn3x2,turn3x3]
  ac_rfl

theorem turn4x3 (f : Score) (w : W6) : S4 f (x3 w) = S4 f w := by
  have h1 : (x4 (x3 w)) = (x3 (x2 (x4 (x4 w)))) := by
    simp only [x2,x3,x4,flip_flip]
  have h2 : (x4 (x4 (x3 w))) = (x2 (x4 (x4 (x4 w)))) := by
    simp only [x2,x3,x4,flip_flip]
  have h3 : (x4 (x4 (x4 (x3 w)))) = (x3 (x3 (x4 w))) := by
    simp only [x3,x4,flip_flip]
  unfold S4
  rw [h3]
  rw [h2]
  rw [h1]
  simp only [turn3x2,turn3x3]
  ac_rfl

theorem turn4x4 (f : Score) (w : W6) : S4 f (x4 w) = S4 f w := by
  have h3 : (x4 (x4 (x4 (x4 w)))) = w := by
    simp only [x4,flip_flip]
  unfold S4
  rw [h3]
  ac_rfl

theorem turn5x2 (f : Score) (w : W6) : S5 f (x2 w) = S5 f w := by
  have h1 : (x5 (x2 w)) = (x4 (x4 (x4 (x5 (x5 w))))) := by
    simp only [x2,x4,x5,flip_flip]
  have h2 : (x5 (x5 (x2 w))) = (x4 (x5 w)) := by
    simp only [x2,x4,x5,flip_flip]
  have h3 : (x5 (x5 (x5 (x2 w)))) = (x4 (x3 (x3 (x5 (x5 (x5 w)))))) := by
    simp only [x2,x3,x4,x5,flip_flip]
  have h4 : (x5 (x5 (x5 (x5 (x2 w))))) = (x3 (x2 (x5 (x5 (x5 (x5 w)))))) := by
    simp only [x2,x3,x5,flip_flip]
  unfold S5
  rw [h4]
  rw [h3]
  rw [h2]
  rw [h1]
  simp only [turn4x2,turn4x3,turn4x4]
  ac_rfl

theorem turn5x3 (f : Score) (w : W6) : S5 f (x3 w) = S5 f w := by
  have h1 : (x5 (x3 w)) = (x4 (x4 (x3 (x5 (x5 w))))) := by
    simp only [x3,x4,x5,flip_flip]
  have h2 : (x5 (x5 (x3 w))) = (x3 (x3 (x5 (x5 (x5 w))))) := by
    simp only [x3,x5,flip_flip]
  have h3 : (x5 (x5 (x5 (x3 w)))) = (x4 (x4 (x5 w))) := by
    simp only [x3,x4,x5,flip_flip]
  have h4 : (x5 (x5 (x5 (x5 (x3 w))))) = (x4 (x2 (x5 (x5 (x5 (x5 w)))))) := by
    simp only [x2,x3,x4,x5,flip_flip]
  unfold S5
  rw [h4]
  rw [h3]
  rw [h2]
  rw [h1]
  simp only [turn4x2,turn4x3,turn4x4]
  ac_rfl

theorem turn5x4 (f : Score) (w : W6) : S5 f (x4 w) = S5 f w := by
  have h1 : (x5 (x4 w)) = (x4 (x3 (x3 (x5 (x5 w))))) := by
    simp only [x3,x4,x5,flip_flip]
  have h2 : (x5 (x5 (x4 w))) = (x3 (x2 (x5 (x5 (x5 w))))) := by
    simp only [x2,x3,x4,x5,flip_flip]
  have h3 : (x5 (x5 (x5 (x4 w)))) = (x2 (x5 (x5 (x5 (x5 w))))) := by
    simp only [x2,x4,x5,flip_flip]
  have h4 : (x5 (x5 (x5 (x5 (x4 w))))) = (x4 (x4 (x4 (x5 w)))) := by
    simp only [x4,x5,flip_flip]
  unfold S5
  rw [h4]
  rw [h3]
  rw [h2]
  rw [h1]
  simp only [turn4x2,turn4x3,turn4x4]
  ac_rfl

theorem turn5x5 (f : Score) (w : W6) : S5 f (x5 w) = S5 f w := by
  have h4 : (x5 (x5 (x5 (x5 (x5 w))))) = w := by
    simp only [x5,flip_flip]
  unfold S5
  rw [h4]
  ac_rfl

theorem sym_x2 (f : Score) (w : W6) : S6 f (x2 w) = S6 f w := by
  have h1 : (x6 (x2 w)) = (x5 (x5 (x5 (x5 (x6 (x6 w)))))) := by
    simp only [x2,x5,x6,flip_flip]
  have h2 : (x6 (x6 (x2 w))) = (x5 (x6 w)) := by
    simp only [x2,x5,x6,flip_flip]
  have h3 : (x6 (x6 (x6 (x2 w)))) = (x5 (x4 (x4 (x4 (x6 (x6 (x6 w))))))) := by
    simp only [x2,x4,x5,x6,flip_flip]
  have h4 : (x6 (x6 (x6 (x6 (x2 w))))) = (x4 (x3 (x3 (x6 (x6 (x6 (x6 w))))))) := by
    simp only [x2,x3,x4,x6,flip_flip]
  have h5 : (x6 (x6 (x6 (x6 (x6 (x2 w)))))) = (x3 (x2 (x6 (x6 (x6 (x6 (x6 w))))))) := by
    simp only [x2,x3,x6,flip_flip]
  unfold S6
  rw [h5]
  rw [h4]
  rw [h3]
  rw [h2]
  rw [h1]
  simp only [turn5x2,turn5x3,turn5x4,turn5x5]
  ac_rfl

theorem sym_x3 (f : Score) (w : W6) : S6 f (x3 w) = S6 f w := by
  have h1 : (x6 (x3 w)) = (x5 (x5 (x5 (x4 (x6 (x6 w)))))) := by
    simp only [x3,x4,x5,x6,flip_flip]
  have h2 : (x6 (x6 (x3 w))) = (x4 (x4 (x4 (x6 (x6 (x6 w)))))) := by
    simp only [x3,x4,x6,flip_flip]
  have h3 : (x6 (x6 (x6 (x3 w)))) = (x5 (x5 (x6 w))) := by
    simp only [x3,x5,x6,flip_flip]
  have h4 : (x6 (x6 (x6 (x6 (x3 w))))) = (x5 (x3 (x3 (x6 (x6 (x6 (x6 w))))))) := by
    simp only [x3,x5,x6,flip_flip]
  have h5 : (x6 (x6 (x6 (x6 (x6 (x3 w)))))) = (x4 (x2 (x6 (x6 (x6 (x6 (x6 w))))))) := by
    simp only [x2,x3,x4,x6,flip_flip]
  unfold S6
  rw [h5]
  rw [h4]
  rw [h3]
  rw [h2]
  rw [h1]
  simp only [turn5x2,turn5x3,turn5x4,turn5x5]
  ac_rfl

theorem sym_x4 (f : Score) (w : W6) : S6 f (x4 w) = S6 f w := by
  have h1 : (x6 (x4 w)) = (x5 (x5 (x4 (x4 (x6 (x6 w)))))) := by
    simp only [x4,x5,x6,flip_flip]
  have h2 : (x6 (x6 (x4 w))) = (x4 (x4 (x3 (x6 (x6 (x6 w)))))) := by
    simp only [x3,x4,x6,flip_flip]
  have h3 : (x6 (x6 (x6 (x4 w)))) = (x3 (x3 (x6 (x6 (x6 (x6 w)))))) := by
    simp only [x3,x4,x6,flip_flip]
  have h4 : (x6 (x6 (x6 (x6 (x4 w))))) = (x5 (x5 (x5 (x6 w)))) := by
    simp only [x4,x5,x6,flip_flip]
  have h5 : (x6 (x6 (x6 (x6 (x6 (x4 w)))))) = (x5 (x2 (x6 (x6 (x6 (x6 (x6 w))))))) := by
    simp only [x2,x4,x5,x6,flip_flip]
  unfold S6
  rw [h5]
  rw [h4]
  rw [h3]
  rw [h2]
  rw [h1]
  simp only [turn5x2,turn5x3,turn5x4,turn5x5]
  ac_rfl

theorem sym_x5 (f : Score) (w : W6) : S6 f (x5 w) = S6 f w := by
  have h1 : (x6 (x5 w)) = (x5 (x4 (x4 (x4 (x6 (x6 w)))))) := by
    simp only [x4,x5,x6,flip_flip]
  have h2 : (x6 (x6 (x5 w))) = (x4 (x3 (x3 (x6 (x6 (x6 w)))))) := by
    simp only [x3,x4,x5,x6,flip_flip]
  have h3 : (x6 (x6 (x6 (x5 w)))) = (x3 (x2 (x6 (x6 (x6 (x6 w)))))) := by
    simp only [x2,x3,x5,x6,flip_flip]
  have h4 : (x6 (x6 (x6 (x6 (x5 w))))) = (x2 (x6 (x6 (x6 (x6 (x6 w)))))) := by
    simp only [x2,x5,x6,flip_flip]
  have h5 : (x6 (x6 (x6 (x6 (x6 (x5 w)))))) = (x5 (x5 (x5 (x5 (x6 w))))) := by
    simp only [x5,x6,flip_flip]
  unfold S6
  rw [h5]
  rw [h4]
  rw [h3]
  rw [h2]
  rw [h1]
  simp only [turn5x2,turn5x3,turn5x4,turn5x5]
  ac_rfl

theorem sym_x6 (f : Score) (w : W6) : S6 f (x6 w) = S6 f w := by
  have h5 : (x6 (x6 (x6 (x6 (x6 (x6 w)))))) = w := by
    simp only [x6,flip_flip]
  unfold S6
  rw [h5]
  ac_rfl

end Moments.Six

noncomputable section
namespace Moments.Six
open Arc

open Finset
variable {V : Type} [Fintype V]

theorem expect_strict_negative {w : Weights V} (hw : 0 ≤ w) (hn : ∃ i, 0 < w i) (x : Weights V)
    (h : ∀ i, x i < 0) : pair w x < 0 := by
  obtain ⟨i,hi⟩ := hn
  exact sum_neg' (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw j) (h j).le)
    ⟨i,mem_univ i,mul_neg_of_pos_of_neg hi (h i)⟩

def draw3 (G : Graph V) (a b c : V) : W3 :=
  ⟨edge G a b,edge G a c,edge G b c⟩

def draw4 (G : Graph V) (a b c d : V) : W4 :=
  ⟨draw3 G a b c, edge G a d, edge G b d, edge G c d⟩

def draw5 (G : Graph V) (a b c d e : V) : W5 :=
  ⟨draw4 G a b c d, edge G a e, edge G b e, edge G c e, edge G d e⟩

def draw6 (G : Graph V) (a b c d e u : V) : W6 :=
  ⟨draw5 G a b c d e, edge G a u, edge G b u, edge G c u, edge G d u, edge G e u⟩

def eval (G : Graph V) (f : Score) (a b c d e u : V) : ℝ :=
  f (draw6 G a b c d e u)

def avg (G : Graph V) (w : Weights V) (f : Score) : ℝ :=
  pair w fun a => pair w fun b => pair w fun c =>
    pair w fun d => pair w fun e => pair w fun u => eval G f a b c d e u

theorem avg_add (G : Graph V) (w : Weights V) (f g : Score) :
    avg G w (fun v => f v + g v) = avg G w f + avg G w g := by
  simp only [avg,eval,Int.cast_add,expect_add]

variable {G : Graph V} (o : Oriented G) (w : Weights V)
include o

omit [Fintype V] in
theorem valid (nt : ¬Triangle G) (a b c d e u : V) :
    (draw6 G a b c d e u).ok = true := by
  simp [draw6,draw5,draw4,draw3,W6.ok,W5.ok,W4.ok,W3.ok,edge_ok o nt]

omit [Fintype V] in
theorem draw_x2 (a b c d e u : V) :
    x2 (draw6 G a b c d e u) = draw6 G b a c d e u := by
  simp [draw6,draw5,draw4,draw3,x2,edge_flip o]

theorem avg_x2 (f : Score) : avg G w (fun v => f (x2 v)) = avg G w f := by
  have hh (a b c d e u : V) : eval G (fun v => f (x2 v)) a b c d e u =
      eval G f b a c d e u := by
    simp [eval,draw_x2 o]
  unfold avg
  simp_rw [hh]
  exact interchange w (fun a b => pair w fun c => pair w fun d => pair w fun e => pair w fun u => eval G f b a c d e u)

omit [Fintype V] in
theorem draw_x3 (a b c d e u : V) :
    x3 (draw6 G a b c d e u) = draw6 G b c a d e u := by
  simp [draw6,draw5,draw4,draw3,x3,edge_flip o]

theorem avg_x3 (f : Score) : avg G w (fun v => f (x3 v)) = avg G w f := by
  have hh (a b c d e u : V) : eval G (fun v => f (x3 v)) a b c d e u =
      eval G f b c a d e u := by
    simp [eval,draw_x3 o]
  unfold avg
  simp_rw [hh]
  rw [interchange w (fun a b => pair w fun c => pair w fun d => pair w fun e => pair w fun u => eval G f b c a d e u)]
  apply congrArg (pair w)
  funext b
  exact interchange w (fun a c => pair w fun d => pair w fun e => pair w fun u => eval G f b c a d e u)

omit [Fintype V] in
theorem draw_x4 (a b c d e u : V) :
    x4 (draw6 G a b c d e u) = draw6 G b c d a e u := by
  simp [draw6,draw5,draw4,draw3,x4,edge_flip o]

theorem avg_x4 (f : Score) : avg G w (fun v => f (x4 v)) = avg G w f := by
  have hh (a b c d e u : V) : eval G (fun v => f (x4 v)) a b c d e u =
      eval G f b c d a e u := by
    simp [eval,draw_x4 o]
  unfold avg
  simp_rw [hh]
  rw [interchange w (fun a b => pair w fun c => pair w fun d => pair w fun e => pair w fun u => eval G f b c d a e u)]
  apply congrArg (pair w)
  funext b
  rw [interchange w (fun a c => pair w fun d => pair w fun e => pair w fun u => eval G f b c d a e u)]
  apply congrArg (pair w)
  funext c
  exact interchange w (fun a d => pair w fun e => pair w fun u => eval G f b c d a e u)

omit [Fintype V] in
theorem draw_x5 (a b c d e u : V) :
    x5 (draw6 G a b c d e u) = draw6 G b c d e a u := by
  simp [draw6,draw5,draw4,draw3,x5,edge_flip o]

theorem avg_x5 (f : Score) : avg G w (fun v => f (x5 v)) = avg G w f := by
  have hh (a b c d e u : V) : eval G (fun v => f (x5 v)) a b c d e u =
      eval G f b c d e a u := by
    simp [eval,draw_x5 o]
  unfold avg
  simp_rw [hh]
  rw [interchange w (fun a b => pair w fun c => pair w fun d => pair w fun e => pair w fun u => eval G f b c d e a u)]
  apply congrArg (pair w)
  funext b
  rw [interchange w (fun a c => pair w fun d => pair w fun e => pair w fun u => eval G f b c d e a u)]
  apply congrArg (pair w)
  funext c
  rw [interchange w (fun a d => pair w fun e => pair w fun u => eval G f b c d e a u)]
  apply congrArg (pair w)
  funext d
  exact interchange w (fun a e => pair w fun u => eval G f b c d e a u)

omit [Fintype V] in
theorem draw_x6 (a b c d e u : V) :
    x6 (draw6 G a b c d e u) = draw6 G b c d e u a := by
  simp [draw6,draw5,draw4,draw3,x6,edge_flip o]

theorem avg_x6 (f : Score) : avg G w (fun v => f (x6 v)) = avg G w f := by
  have hh (a b c d e u : V) : eval G (fun v => f (x6 v)) a b c d e u =
      eval G f b c d e u a := by
    simp [eval,draw_x6 o]
  unfold avg
  simp_rw [hh]
  rw [interchange w (fun a b => pair w fun c => pair w fun d => pair w fun e => pair w fun u => eval G f b c d e u a)]
  apply congrArg (pair w)
  funext b
  rw [interchange w (fun a c => pair w fun d => pair w fun e => pair w fun u => eval G f b c d e u a)]
  apply congrArg (pair w)
  funext c
  rw [interchange w (fun a d => pair w fun e => pair w fun u => eval G f b c d e u a)]
  apply congrArg (pair w)
  funext d
  rw [interchange w (fun a e => pair w fun u => eval G f b c d e u a)]
  apply congrArg (pair w)
  funext e
  exact interchange w (fun a u => eval G f b c d e u a)

theorem avg_sym (f : Score) : avg G w (S6 f) = 720 * avg G w f := by
  have a1 : avg G w (S1 f) = 1 * avg G w f := by simp [S1]
  have a2 : avg G w (S2 f) = 2 * avg G w f := by
    change avg G w (fun u => S1 f u +
      S1 f (x2 u)) = _
    simp only [avg_add,avg_x2 o,a1]
    ring
  have a3 : avg G w (S3 f) = 6 * avg G w f := by
    change avg G w (fun u => S2 f u +
      S2 f (x3 u) +
      S2 f (x3 (x3 u))) = _
    simp only [avg_add,avg_x3 o,a2,
      avg_x3 o w (fun v => S2 f (x3 v))]
    ring
  have a4 : avg G w (S4 f) = 24 * avg G w f := by
    change avg G w (fun u => S3 f u +
      S3 f (x4 u) +
      S3 f (x4 (x4 u)) +
      S3 f (x4 (x4 (x4 u)))) = _
    simp only [avg_add,avg_x4 o,a3,
      avg_x4 o w (fun v => S3 f (x4 v)),
      avg_x4 o w (fun v => S3 f (x4 (x4 v)))]
    ring
  have a5 : avg G w (S5 f) = 120 * avg G w f := by
    change avg G w (fun u => S4 f u +
      S4 f (x5 u) +
      S4 f (x5 (x5 u)) +
      S4 f (x5 (x5 (x5 u))) +
      S4 f (x5 (x5 (x5 (x5 u))))) = _
    simp only [avg_add,avg_x5 o,a4,
      avg_x5 o w (fun v => S4 f (x5 v)),
      avg_x5 o w (fun v => S4 f (x5 (x5 v))),
      avg_x5 o w (fun v => S4 f (x5 (x5 (x5 v))))]
    ring
  have a6 : avg G w (S6 f) = 720 * avg G w f := by
    change avg G w (fun u => S5 f u +
      S5 f (x6 u) +
      S5 f (x6 (x6 u)) +
      S5 f (x6 (x6 (x6 u))) +
      S5 f (x6 (x6 (x6 (x6 u)))) +
      S5 f (x6 (x6 (x6 (x6 (x6 u)))))) = _
    simp only [avg_add,avg_x6 o,a5,
      avg_x6 o w (fun v => S5 f (x6 v)),
      avg_x6 o w (fun v => S5 f (x6 (x6 v))),
      avg_x6 o w (fun v => S5 f (x6 (x6 (x6 v)))),
      avg_x6 o w (fun v => S5 f (x6 (x6 (x6 (x6 v)))))]
    ring

  exact a6

theorem negative (nt : ¬Triangle G) (hw : 0 ≤ w) (h1 : total w = 1)
    {f : Score} (h : Negative f) : avg G w f < 0 := by
  have hn : ∃ i, 0 < w i := by
    by_contra! he
    have e : total w ≤ 0 := sum_nonpos fun i _ => he i
    linarith
  have q : avg G w (S6 f) < 0 := by
    apply expect_strict_negative hw hn
    intro a
    apply expect_strict_negative hw hn
    intro b
    apply expect_strict_negative hw hn
    intro c
    apply expect_strict_negative hw hn
    intro d
    apply expect_strict_negative hw hn
    intro e
    apply expect_strict_negative hw hn
    intro u

    exact Int.cast_lt_zero.mpr (h _ (valid o nt a b c d e u))
  rw [avg_sym o] at q
  linarith

end Moments.Six
end

/- 4. Scores, exhaustive coverage and accelerated evaluation -/

namespace Moments.Six
open Arc

/-- Common denominator, proposed degree, and the coefficient of the common set. -/
structure Scale where
  D : Nat
  T : Nat
  B : Nat

def allPlus : List Arc → Bool
  | [] => true
  | plus :: t => allPlus t
  | _ => false

def openEnd : List Arc → Bool
  | [] => true
  | minus :: _ => false
  | _ :: t => openEnd t

def remainder (v : List Arc) : Bool := openEnd v && !(allPlus v)

def Scale.fac (s : Scale) : Int := 5 * (s.D : Int) * s.D

def deg (s : Scale) (e : Arc) : Int :=
  (if e = plus then (s.D : Int) else 0) - s.T

def linear (s : Scale) (v : List Arc) : Int :=
  (if remainder v then (s.D : Int) else 0) + (if allPlus v then (s.B : Int) else 0) - s.T

def missing2 (v w : List Arc) (e : Arc) : Int :=
  if allPlus v && allPlus w && decide (e = gap) then 1 else 0

def tangent (s : Scale) (r : Nat) (v w : List Arc) (e : Arc) : Int :=
  5 * (2 * (r : Int) * ((if remainder v then (s.D : Int) else 0) - s.T) +
    (r : Int) * r) + 2 * (s.D : Int) * s.D * missing2 v w e

inductive Short
  | two | next | three

inductive Long
  | short (u : Short) | next | four | five

def Short.ok (j : Short) (w : W3) : Bool := match j with
  | .two => allPlus [w.a]
  | .next => allPlus [w.b,w.c]
  | .three => allPlus [w.b,w.c]

def Short.val (s : Scale) (j : Short) (w : W3) (k l m : Arc) : Int :=
  if j.ok w then
    match j with
    | .two | .next => linear s [k,l]
    | .three => linear s [k,l,m]
  else 0

def Long.val (s : Scale) (j : Long) (w : W6) : Int :=
  let v := w.p
  match j with
  | .short u => Short.val s u v.p.p w.k w.l w.m
  | .next => if allPlus [v.p.d,v.p.e,v.p.f] then linear s [w.k,w.l,w.m] else 0
  | .four => if allPlus [v.p.d,v.p.e,v.p.f] then linear s [w.k,w.l,w.m,w.n] else 0
  | .five => if allPlus [v.g,v.h,v.i,v.j] then linear s [w.k,w.l,w.m,w.n,w.o] else 0

def chooseQ (s : Scale) (r : Nat) (four : Bool) (w : W6) : Int :=
  let v := w.p
  let q := v.p
  if four then
    if allPlus [q.d,q.e,q.f] then tangent s r [v.g,v.h,v.i,v.j] [w.k,w.l,w.m,w.n] w.o else 0
  else
    if allPlus [q.p.b,q.p.c] then tangent s r [v.g,v.h,v.i] [w.k,w.l,w.m] w.o else 0

abbrev Lines := List (Long × Nat)
abbrev Curves := List (Bool × Nat × Nat)

def lineVal (s : Scale) (w : W6) : Lines → Int
  | [] => 0
  | (j,z) :: t => (z : Int) * Long.val s j w + lineVal s w t

def curveVal (s : Scale) (w : W6) : Curves → Int
  | [] => 0
  | (j,r,z) :: t => (z : Int) * chooseQ s r j w + curveVal s w t

/-- Radix-three indices are only arguments of arbitrary integer-valued functions. -/
def digit : Arc → Nat
  | gap => 0
  | plus => 1
  | minus => 2

def i2 (a b : Arc) : Nat := digit a + 3 * digit b
def i3 (a b c : Arc) : Nat := digit a + 3 * i2 b c
def i4 (a b c d : Arc) : Nat := digit a + 3 * i3 b c d
def i5 (a b c d e : Arc) : Nat := digit a + 3 * i4 b c d e

abbrev Rows := List (Nat → Int)

def dot (i j : Nat) : Rows → Int
  | [] => 0
  | r :: t => r i * r j + dot i j t

abbrev LocalRows := List (Short × Rows)
abbrev CurvedRows := List (Nat × Rows)

def localVal (s : Scale) (w : W6) : LocalRows → Int
  | [] => 0
  | (j,b) :: t =>
    let q := w.p.p
    dot (i3 q.d q.e q.f) (i3 w.p.g w.p.h w.p.i) b *
      Short.val s j q.p w.k w.l w.m + localVal s w t

def curvedVal (s : Scale) (w : W6) : CurvedRows → Int
  | [] => 0
  | (r,b) :: t =>
    let q := w.p.p
    dot (i2 q.p.b q.p.c) (i2 q.d q.e) b *
      (if q.p.a = plus then tangent s r [w.p.g,w.p.h] [w.k,w.l] w.o else 0) +
        curvedVal s w t

structure Book where
  degree : W5 → Int
  line : W5 → Lines
  curve : W4 → Curves
  zero : Rows
  one : Rows
  two : Arc → Rows
  three : W3 → LocalRows
  four : W4 → Rows
  bend : CurvedRows

def rawD (s : Scale) (b : Book) : Score :=
  fun w => b.degree w.p * deg s w.k

def rawL (s : Scale) (b : Book) : Score :=
  fun w => lineVal s w (b.line w.p)

def rawC (s : Scale) (b : Book) : Score :=
  fun w => curveVal s w (b.curve w.p.p)

def raw0 (b : Book) : Score :=
  fun w =>
    let t := w.p.p.p
    dot (i3 t.a t.b t.c) (i3 w.p.j w.n w.o) b.zero

def raw1 (s : Scale) (b : Book) : Score :=
  fun w =>
    let q := w.p.p
    dot (i3 q.p.a q.p.b q.p.c) (i3 q.d w.p.g w.p.j) b.one * linear s [w.k]

def raw2 (b : Book) : Score :=
  fun w =>
    let q := w.p.p
    dot (i5 q.p.b q.p.c q.d q.e q.f) (i5 w.p.g w.p.h w.k w.l w.o) (b.two q.p.a)

def raw3 (s : Scale) (b : Book) : Score :=
  fun w => localVal s w (b.three w.p.p.p)

def raw4 (b : Book) : Score :=
  fun w => dot (i4 w.p.g w.p.h w.p.i w.p.j) (i4 w.k w.l w.m w.n) (b.four w.p.p)

def rawB (s : Scale) (b : Book) : Score :=
  fun w => curvedVal s w b.bend

def formula (s : Scale) (b : Book) : Score := fun w =>
  5 * (s.D : Int) * (rawD s b w + rawL s b w + raw1 s b w + raw3 s b w) +
    (rawC s b w + rawB s b w) + s.fac * (raw0 b w + raw2 b w + raw4 b w)

end Moments.Six

namespace Moments.Six
open Arc

theorem cyc_swap (a b c : Arc) :
    cycleOK a.flip c b = cycleOK a b c := by cases a <;> cases b <;> cases c <;> rfl

theorem cyc_rot (a b c : Arc) :
    cycleOK c a.flip b.flip = cycleOK a b c := by cases a <;> cases b <;> cases c <;> rfl

theorem ok2 (w : W6) : (x2 w).ok = w.ok := by
  simp only [x2,W6.ok,W5.ok,W4.ok,W3.ok,cyc_swap]
  ac_rfl

theorem ok3 (w : W6) : (x3 w).ok = w.ok := by
  simp only [x3,W6.ok,W5.ok,W4.ok,W3.ok,cyc_swap,cyc_rot]
  ac_rfl

theorem ok4 (w : W6) : (x4 w).ok = w.ok := by
  simp only [x4,W6.ok,W5.ok,W4.ok,W3.ok,cyc_swap,cyc_rot]
  ac_rfl

theorem ok5 (w : W6) : (x5 w).ok = w.ok := by
  simp only [x5,W6.ok,W5.ok,W4.ok,W3.ok,cyc_swap,cyc_rot]
  ac_rfl

theorem ok6 (w : W6) : (x6 w).ok = w.ok := by
  simp only [x6,W6.ok,W5.ok,W4.ok,W3.ok,cyc_rot]
  ac_rfl


def shift (t : W6 → W6) : Nat → W6 → W6
  | 0, w => w
  | k+1, w => t (shift t k w)

def Stable (f : Score) (t : W6 → W6) : Prop :=
  ∀ w, (t w).ok = w.ok ∧ S6 f (t w) = S6 f w

theorem Stable.shifted {f : Score} {t : W6 → W6} (h : Stable f t) (k : Nat) :
    Stable f (shift t k) := by
  induction k with
  | zero => exact fun _ => ⟨rfl,rfl⟩
  | succ k ih =>
    intro w
    exact ⟨(h _).1.trans (ih w).1,(h _).2.trans (ih w).2⟩

theorem Stable.combo {f : Score} {t u : W6 → W6} (h : Stable f t) (g : Stable f u) :
    Stable f (fun w => t (u w)) := fun w =>
  ⟨(h _).1.trans (g w).1,(h _).2.trans (g w).2⟩

def perm (n : Nat) (w : W6) : W6 :=
  shift x2 (n%2) (shift x3 (n/2%3) (shift x4 (n/6%4) (shift x5 (n/24%5) w)))

def full (n : Nat) (w : W6) : W6 :=
  perm (n%120) (shift x6 (n/120%6) w)

theorem stable_perm (f : Score) (n : Nat) : Stable f (perm n) := by
  have s2 : Stable f x2 := fun w => ⟨ok2 w,sym_x2 f w⟩
  have s3 : Stable f x3 := fun w => ⟨ok3 w,sym_x3 f w⟩
  have s4 : Stable f x4 := fun w => ⟨ok4 w,sym_x4 f w⟩
  have s5 : Stable f x5 := fun w => ⟨ok5 w,sym_x5 f w⟩

  exact (s2.shifted _).combo ((s3.shifted _).combo ((s4.shifted _).combo (s5.shifted _)))

theorem stable_full (f : Score) (n : Nat) : Stable f (full n) := by
  have s6 : Stable f x6 := fun w => ⟨ok6 w,sym_x6 f w⟩
  exact (stable_perm f _).combo (s6.shifted _)

def Depends (t : W6 → W6) : Prop := ∀ v w, v.p = w.p → (t v).p = (t w).p

theorem Depends.shifted {t : W6 → W6} (h : Depends t) (n : Nat) :
    Depends (shift t n) := by
  induction n with
  | zero => exact fun _ _ e => e
  | succ k ih => exact fun _ _ e => h _ _ (ih _ _ e)

def lift (v : W5) : W6 := ⟨v,gap,gap,gap,gap,gap⟩
theorem perm_prefix (n : Nat) (w : W6) : (perm n (lift w.p)).p = (perm n w).p := by
  have d2 : Depends x2 := by intro v u e; simp only [x2,e]
  have d3 : Depends x3 := by intro v u e; simp only [x3,e]
  have d4 : Depends x4 := by intro v u e; simp only [x4,e]
  have d5 : Depends x5 := by intro v u e; simp only [x5,e]

  exact d2.shifted _ _ _ (d3.shifted _ _ _ (d4.shifted _ _ _ (d5.shifted _ _ _ rfl)))

def rank5 (v : W5) : Nat :=
  i5 v.p.e v.p.d v.p.p.c v.p.p.b v.p.p.a * 243 + i5 v.j v.i v.h v.g v.p.f

def rank6 (w : W6) : Nat := rank5 w.p * 243 + i5 w.o w.n w.m w.l w.k

theorem digit_le (x : Arc) : digit x ≤ 2 := by cases x <;> decide

theorem first_le (w z : W6) (e : rank6 w ≤ rank6 z) : rank5 w.p ≤ rank5 z.p := by
  unfold rank6 i5 i4 i3 i2 at e
  have a := digit_le z.k
  have b := digit_le z.l
  have c := digit_le z.m
  have d := digit_le z.n
  have h := digit_le z.o
  omega

def tiny (hint : W5 → Nat) (v : W5) : Bool :=
  decide (rank5 v ≤ rank5 (perm (hint v) (lift v)).p)

def succeeds (pick : W6 → Nat) (f : Score) (w : W6) : Bool :=
  !w.ok || decide (rank6 (full (pick w) w) < rank6 w) || decide (S6 f w < 0)

def tips (v : W5) (p : W6 → Bool) : Bool :=
  allA fun k => allA fun l => allA fun m => allA fun n => allA fun o => p ⟨v,k,l,m,n,o⟩

theorem tips_spec {p : W6 → Bool} (w : W6) (h : tips w.p p = true) : p w = true :=
  allA_spec (allA_spec (allA_spec (allA_spec (allA_spec h _) _) _) _) _

def scan (p : W5 → Bool) : Bool :=
  allA fun a => allA fun b => allA fun c => allA fun d => allA fun e =>
  allA fun f => allA fun g => allA fun h => allA fun i => allA fun j =>
    p ⟨⟨⟨a,b,c⟩,d,e,f⟩,g,h,i,j⟩

theorem scan_spec {p : W5 → Bool} (h : scan p = true) (v : W5) : p v = true := by
  obtain ⟨⟨⟨a,b,c⟩,d,e,f⟩,g,i,j,k⟩ := v
  exact allA_spec (allA_spec (allA_spec (allA_spec (allA_spec
    (allA_spec (allA_spec (allA_spec (allA_spec (allA_spec h a) b) c) d) e) f) g) i) j) k

def verify (hint : W5 → Nat) (pick : W6 → Nat) (f : Score) : Bool :=
  scan fun v => !v.ok || !tiny hint v || tips v (succeeds pick f)

theorem cover {hint : W5 → Nat} {pick : W6 → Nat} {f : Score}
    (h : verify hint pick f = true) : Negative f := by
  classical
  intro x hx
  by_contra! bad
  let P (n : ℕ) := ∃ w, rank6 w = n ∧ w.ok = true ∧ 0 ≤ S6 f w
  have ex : ∃ n, P n := ⟨_,x,rfl,hx,bad⟩
  obtain ⟨w,e,hw,hw'⟩ := Nat.find_spec ex
  have minimal {t : W6 → W6} (ht : Stable f t) : rank6 w ≤ rank6 (t w) := by
    rw [e]
    exact Nat.find_min' ex ⟨_,rfl,(ht w).1.trans hw,by rw [(ht w).2];exact hw'⟩
  have sm : tiny hint w.p = true := by
    unfold tiny
    rw [perm_prefix]
    exact decide_eq_true (first_le _ _ (minimal (stable_perm f _)))
  have hp : w.p.ok = true := by
    simp only [W6.ok,Bool.and_eq_true] at hw
    exact hw.1.1.1.1.1.1.1.1.1.1
  have ok : tips w.p (succeeds pick f) = true := by
    have u := scan_spec h w.p
    simpa [hp,sm] using u
  have found := tips_spec w ok
  have big := minimal (stable_full f (pick w))
  simp [succeeds,hw,not_lt.mpr big,not_lt.mpr hw'] at found

end Moments.Six

namespace Moments.Six
open Arc

structure Box (α : Type) where
  get : α

abbrev Gram := Nat → Nat → Int

def quickLocal (s : Scale) (w : W6) : List (Short × Gram) → Int
  | [] => 0
  | (j,b) :: t =>
    let q := w.p.p
    b (i3 q.d q.e q.f) (i3 w.p.g w.p.h w.p.i) *
      Short.val s j q.p w.k w.l w.m + quickLocal s w t

def quickCurve (s : Scale) (w : W6) : List (Nat × Gram) → Int
  | [] => 0
  | (r,b) :: t =>
    let q := w.p.p
    b (i2 q.p.b q.p.c) (i2 q.d q.e) *
      (if q.p.a = plus then tangent s r [w.p.g,w.p.h] [w.k,w.l] w.o else 0) +
        quickCurve s w t

def combine (s : Scale) (b : Book) (a0 a1 : Box Gram)
    (a2 : Box (Arc → Box Gram)) (a3 : Box (W3 → List (Short × Gram)))
    (a4 : Box (W4 → Box Gram)) (ab : List (Nat × Gram)) : Box Score :=
  ⟨fun w =>
    let v := w.p
    let q := v.p
    let t := q.p
    let d := i3 t.a t.b t.c
    let z0 := a0.get d (i3 v.j w.n w.o)
    let z1 := a1.get d (i3 q.d v.g v.j) * linear s [w.k]
    let z2 := (a2.get t.a).get (i5 t.b t.c q.d q.e q.f) (i5 v.g v.h w.k w.l w.o)
    let z3 := quickLocal s w (a3.get t)
    let z4 := (a4.get q).get (i4 v.g v.h v.i v.j) (i4 w.k w.l w.m w.n)
    5 * (s.D : Int) * (rawD s b w + rawL s b w + z1 + z3) +
      (rawC s b w + quickCurve s w ab) + s.fac * (z0 + z2 + z4)⟩

end Moments.Six

/- 5. Averaging each kind of term -/

noncomputable section
namespace Moments.Six
open Finset
variable {V : Type} [Fintype V]

open Arc
/-- The unit is the common denominator for every degree and tangent parameter. -/
structure Fits (s : Scale) (c b : ℝ) : Prop where
  positive : 0 < (s.D : ℝ)
  degree : (s.T : ℝ) = s.D * c
  old : (s.B : ℝ) = s.D * b
  order : c ≤ b

def view (G : Graph V) (t : List V) (v : V) := t.map (fun i => edge G i v)
def members (t : List V) : V → Prop := fun i => i ∈ t

def Pointed (t : List V) (G : Graph V) : Prop :=
  (∃ a, a ∈ t) ∧ (∃ j, ∀ a, a ∈ t → a = j ∨ G a j)

variable {G : Graph V} {x : Weights V} {s : Scale} {c b : ℝ}

omit [Fintype V] in
theorem all_cons (a : Arc) (l : List Arc) :
    allPlus (a :: l) = true ↔ a = plus ∧ allPlus l = true := by
  cases a <;> simp [allPlus]

omit [Fintype V] in
theorem open_cons (a : Arc) (l : List Arc) :
    openEnd (a :: l) = true ↔ a ≠ minus ∧ openEnd l = true := by
  cases a <;> simp [openEnd]

omit [Fintype V] in
theorem all_iff (G : Graph V) (t : List V) (v : V) :
    allPlus (view G t v) = true ↔ core G (members t) v := by
  unfold core members
  induction t with
  | nil => simp [allPlus,view]
  | cons a t ih =>
    change allPlus (edge G a v :: view G t v) = true ↔ _
    simp [all_cons,edge_plus,ih]

omit [Fintype V] in
theorem open_iff (o : Oriented G) (t : List V) (v : V) :
    openEnd (view G t v) = true ↔ ∀ a, a ∈ t → ¬G v a := by
  induction t with
  | nil => simp [openEnd,view]
  | cons a t ih =>
    change openEnd (edge G a v :: view G t v) = true ↔ _
    simp [open_cons,Ne,edge_minus o,ih]

omit [Fintype V] in
theorem remainder_iff (o : Oriented G) (t : List V) (v : V) :
    remainder (view G t v) = true ↔ rest G (members t) v := by
  simp only [remainder,Bool.and_eq_true,open_iff o,rest,members]
  rw [← all_iff]
  simp

theorem pair_bit (x : Weights V) (U : V → Prop) :
    pair x (fun v => bit (U v)) = total (restrict x U) := by
  rw [pair_symm]
  rfl

theorem pair_subtract (x a d : Weights V) :
    pair x (fun i => a i - d i) = pair x a - pair x d := by
  simp [pair,mul_sub,sum_sub_distrib]

theorem avg_degree (h : Fits s c b) (m : Regular G x c) (a : V) :
    pair x (fun i => (deg s (edge G a i) : ℝ)) = 0 := by
  have form (i) : (deg s (edge G a i) : ℝ) =
      (s.D : ℝ) * bit (G a i) - s.T := by
    rw [← edge_plus (G := G) (i := a) (j := i)]
    cases edge G a i <;> simp [deg,bit]
  simp only [form,pair_subtract,expect_const,expectBit,constant_total,m.unit,m.rows,h.degree]
  ring

omit [Fintype V] in
theorem linear_at (o : Oriented G) (s : Scale) (t : List V) (i : V) :
    (linear s (view G t i) : ℝ) =
      (s.D : ℝ) * bit (rest G (members t) i) +
      (s.B : ℝ) * bit (core G (members t) i) - s.T := by
  rw [← remainder_iff o,← all_iff]
  by_cases p : remainder (view G t i) = true <;>
    by_cases q : allPlus (view G t i) = true <;> simp [linear,p,q,bit]

theorem avg_linear (h : Fits s c b) (m : Minimal G x c) (t : List V) (ht : Pointed t G) :
    0 ≤ pair x (fun i => (linear s (view G t i) : ℝ)) := by
  have v := region_of_witness m.orient m.free (members t) ht.1 ht.2
  simp only [linear_at m.orient,pair_subtract,expect_add,expect_const,pair_bit,constant_total,
    m.unit,h.degree,h.old]
  linarith only [mul_le_mul_of_nonneg_left (v.linear m h.order) h.positive.le]

omit [Fintype V] in
theorem missing_at (G : Graph V) (t : List V) (i j : V) :
    (missing2 (view G t i) (view G t j) (edge G i j) : ℝ) =
    bit (core G (members t) i) * bit (core G (members t) j) * bit (blank G i j) := by
  rw [← all_iff,← all_iff,← edge_gap]
  unfold missing2
  cases allPlus (view G t i) <;> cases allPlus (view G t j) <;>
    cases edge G i j <;> simp [bit]

theorem avg_missing (G : Graph V) (x : Weights V) (t : List V) :
    pair x (fun i => pair x fun j =>
      (missing2 (view G t i) (view G t j) (edge G i j) : ℝ)) =
    energy G (restrict x (core G (members t))) := by
  simp only [missing_at,energy,pair,step,restrict,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

omit [Fintype V] in
theorem tangent_at (o : Oriented G) (s : Scale) (r : Nat) (t : List V) (i j : V) :
    (tangent s r (view G t i) (view G t j) (edge G i j) : ℝ) =
    5 * (2 * (r : ℝ) * ((s.D : ℝ) * bit (rest G (members t) i) - s.T) +
      (r : ℝ) * r) + 2 * (s.D : ℝ) * s.D *
        (missing2 (view G t i) (view G t j) (edge G i j) : ℝ) := by
  rw [← remainder_iff o]
  unfold tangent
  cases remainder (view G t i) <;> simp [bit]

theorem avg_tangent (h : Fits s c b) (m : Regular G x c) (t : List V)
    (ht : Pointed t G) (r : Nat) :
    0 ≤ pair x (fun i => pair x fun j =>
      (tangent s r (view G t i) (view G t j) (edge G i j) : ℝ)) := by
  have v := region_of_witness m.orient m.free (members t) ht.1 ht.2
  have D := h.positive
  have z := v.quadratic m (r := (r:ℝ) / s.D) (by positivity)
  have a := mul_nonneg (sq_nonneg (s.D : ℝ)) z
  field_simp at a
  simp only [tangent_at m.orient,expect_add,constant_total,m.unit,mul_one]
  simp only [pair_subtract,expect_const,expect_add,constant_total,pair_bit,avg_missing,m.unit,
    h.degree]
  linarith only [a]

end Moments.Six
end

noncomputable section
namespace Moments.Six
open Finset
variable {V : Type} [Fintype V]

open Arc
variable {G : Graph V} {x : Weights V} {s : Scale} {c b : ℝ}
omit [Fintype V] in
theorem point1 (G : Graph V) (a : V) : Pointed [a] G :=
  ⟨⟨a,by simp⟩,a,by simp⟩

omit [Fintype V] in
theorem point2 {a d : V} (h : allPlus [edge G a d] = true) : Pointed [a,d] G := by
  simp only [all_cons,edge_plus] at h
  exact ⟨⟨a,by simp⟩,d,by simp [h.1]⟩

omit [Fintype V] in
theorem next2 {a d e : V} (h : allPlus [edge G a e,edge G d e] = true) :
    Pointed [a,d] G := by
  simp only [all_cons,edge_plus] at h
  exact ⟨⟨a,by simp⟩,e,by simp [h.1,h.2.1]⟩

omit [Fintype V] in
theorem point3 {a d e : V} (h : allPlus [edge G a e,edge G d e] = true) :
    Pointed [a,d,e] G := by
  simp only [all_cons,edge_plus] at h
  exact ⟨⟨a,by simp⟩,e,by simp [h.1,h.2.1]⟩

omit [Fintype V] in
theorem next3 {a d e f : V} (h : allPlus [edge G a f,edge G d f,edge G e f] = true) :
    Pointed [a,d,e] G := by
  simp only [all_cons,edge_plus] at h
  exact ⟨⟨a,by simp⟩,f,by simp [h.1,h.2.1,h.2.2.1]⟩

omit [Fintype V] in
theorem point4 {a d e f : V} (h : allPlus [edge G a f,edge G d f,edge G e f] = true) :
    Pointed [a,d,e,f] G := by
  simp only [all_cons,edge_plus] at h
  exact ⟨⟨a,by simp⟩,f,by simp [h.1,h.2.1,h.2.2.1]⟩

omit [Fintype V] in
theorem point5 {a d e f g : V}
    (h : allPlus [edge G a g,edge G d g,edge G e g,edge G f g] = true) :
    Pointed [a,d,e,f,g] G := by
  simp only [all_cons,edge_plus] at h
  exact ⟨⟨a,by simp⟩,g,by simp [h.1,h.2.1,h.2.2.1,h.2.2.2.1]⟩

theorem short_bound (h : Fits s c b) (m : Minimal G x c)
    (a d e : V) (j : Short) :
    0 ≤ pair x (fun i => (Short.val s j (draw3 G a d e)
      (edge G a i) (edge G d i) (edge G e i) : ℝ)) := by
  cases j with
  | two =>
    by_cases t : allPlus [edge G a d] = true
    · simp only [Short.val,Short.ok,draw3,t,ite_true]
      exact avg_linear h m [a,d] (point2 t)
    · simp [Short.val,Short.ok,draw3,t,pair]
  | next =>
    by_cases t : allPlus [edge G a e,edge G d e] = true
    · simp only [Short.val,Short.ok,draw3,t,ite_true]
      exact avg_linear h m [a,d] (next2 t)
    · simp [Short.val,Short.ok,draw3,t,pair]
  | three =>
    by_cases t : allPlus [edge G a e,edge G d e] = true
    · simp only [Short.val,Short.ok,draw3,t,ite_true]
      exact avg_linear h m [a,d,e] (point3 t)
    · simp [Short.val,Short.ok,draw3,t,pair]

theorem long_bound (h : Fits s c b) (m : Minimal G x c)
    (a d e f g : V) (j : Long) :
    0 ≤ pair x (fun i => (Long.val s j (draw6 G a d e f g i) : ℝ)) := by
  cases j with
  | short u => exact short_bound h m a d e u
  | next =>
    by_cases t : allPlus [edge G a f,edge G d f,edge G e f] = true
    · simp only [Long.val,draw6,draw5,draw4,t,ite_true]
      exact avg_linear h m [a,d,e] (next3 t)
    · simp [Long.val,draw6,draw5,draw4,t,pair]
  | four =>
    by_cases t : allPlus [edge G a f,edge G d f,edge G e f] = true
    · simp only [Long.val,draw6,draw5,draw4,t,ite_true]
      exact avg_linear h m [a,d,e,f] (point4 t)
    · simp [Long.val,draw6,draw5,draw4,t,pair]
  | five =>
    by_cases t : allPlus [edge G a g,edge G d g,edge G e g,edge G f g] = true
    · simp only [Long.val,draw6,draw5,t,ite_true]
      exact avg_linear h m [a,d,e,f,g] (point5 t)
    · simp [Long.val,draw6,draw5,t,pair]

theorem tangent_bound (h : Fits s c b) (m : Regular G x c)
    (a d e f : V) (r : Nat) (four : Bool) :
    0 ≤ pair x (fun i => pair x (fun j =>
      (chooseQ s r four (draw6 G a d e f i j) : ℝ))) := by
  cases four
  · by_cases t : allPlus [edge G a e,edge G d e] = true
    · simp only [chooseQ,draw6,draw5,draw4,draw3,t,ite_true,Bool.false_eq_true,ite_false]
      exact avg_tangent h m [a,d,e] (point3 t) r
    · simp [chooseQ,draw6,draw5,draw4,draw3,t,pair]
  · by_cases t : allPlus [edge G a f,edge G d f,edge G e f] = true
    · simp only [chooseQ,draw6,draw5,draw4,t,ite_true]
      exact avg_tangent h m [a,d,e,f] (point4 t) r
    · simp [chooseQ,draw6,draw5,draw4,t,pair]

end Moments.Six
end

noncomputable section
namespace Moments.Six
open Finset
variable {V : Type} [Fintype V]

open Arc
variable {G : Graph V} {x : Weights V} {s : Scale} {c b : ℝ}

theorem nonneg {f : Weights V} (hx : 0 ≤ x) (h : ∀ i, 0 ≤ f i) :
    0 ≤ pair x f := pair_nonneg hx h

theorem constant_right (x f : Weights V) (u : ℝ) :
    pair x (fun i => f i * u) = pair x f * u := by
  unfold pair
  simp only [sum_mul,mul_assoc]

def prodW {T : Type} (x : Weights V) (y : Weights T) : Weights (V × T) :=
  fun v => x v.1 * y v.2

theorem unpack {T : Type} [Fintype T] (x : Weights V) (y : Weights T)
    (f : V × T → ℝ) :
    pair (prodW x y) f = pair x (fun i => pair y fun j => f (i,j)) := by
  unfold pair
  rw [Fintype.sum_prod_type]
  simp only [prodW,mul_sum,mul_assoc]

theorem dot_nn (x : Weights V) (f : V → Nat) (r : Rows) :
    0 ≤ pair x fun i => pair x fun j => (dot (f i) (f j) r : ℝ) := by
  induction r with
  | nil => simp [dot,pair]
  | cons a t ih =>
    simp only [dot,Int.cast_add,Int.cast_mul,expect_add,expect_const]
    rw [constant_right]
    exact add_nonneg (mul_self_nonneg _) ih

theorem dot_pair (x : Weights V) (f : V → V → Nat) (r : Rows) :
    0 ≤ pair x fun a => pair x fun d => pair x fun e => pair x fun g =>
      (dot (f a d) (f e g) r : ℝ) := by
  have h := dot_nn (prodW x x) (fun v => f v.1 v.2) r
  simp only [unpack] at h
  exact h

theorem dot_triple (x : Weights V) (f : V → V → V → Nat) (r : Rows) :
    0 ≤ pair x fun a => pair x fun d => pair x fun e => pair x fun g =>
      pair x fun i => pair x fun j => (dot (f a d e) (f g i j) r : ℝ) := by
  have h := dot_nn (prodW x (prodW x x)) (fun v => f v.1 v.2.1 v.2.2) r
  simp only [unpack] at h
  exact h

theorem zero_nn (G : Graph V) (x : Weights V) (y : Book) :
    0 ≤ avg G x (raw0 y) :=
  dot_triple x (fun a d e => i3 (edge G a d) (edge G a e) (edge G d e)) y.zero

theorem two_nn (G : Graph V) (hx : 0 ≤ x) (y : Book) :
    0 ≤ avg G x (raw2 y) := by
  apply nonneg hx
  intro a
  apply nonneg hx
  intro d
  exact dot_pair x (fun e g => i5 (edge G a e) (edge G d e)
    (edge G a g) (edge G d g) (edge G e g)) (y.two (edge G a d))

theorem four_nn (G : Graph V) (hx : 0 ≤ x) (y : Book) :
    0 ≤ avg G x (raw4 y) := by
  apply nonneg hx
  intro a
  apply nonneg hx
  intro d
  apply nonneg hx
  intro e
  apply nonneg hx
  intro g
  exact dot_nn x (fun i => i4 (edge G a i) (edge G d i)
    (edge G e i) (edge G g i)) (y.four (draw4 G a d e g))

theorem one_nn (h : Fits s c b) (m : Minimal G x c) (y : Book) :
    0 ≤ avg G x (raw1 s y) := by
  apply nonneg m.nn
  intro a
  simp only [eval,raw1,draw6,draw5,draw4,draw3,Int.cast_mul,expect_const]
  simp only [constant_right]
  exact mul_nonneg
    (dot_pair x (fun d e => i3 (edge G a d) (edge G a e) (edge G d e)) y.one)
    (avg_linear h m [a] (point1 G a))

theorem local_nn (h : Fits s c b) (m : Minimal G x c)
    (a d e : V) (l : LocalRows) :
    0 ≤ pair x (fun f => pair x fun i => pair x fun j =>
      (localVal s (draw6 G a d e f i j) l : ℝ)) := by
  induction l with
  | nil => simp [localVal,pair]
  | cons u t ih =>
    obtain ⟨j,r⟩ := u
    simp only [localVal,draw6,draw5,draw4,Int.cast_add,Int.cast_mul,expect_add,expect_const]
    apply add_nonneg _ ih
    simp only [constant_right]
    exact mul_nonneg (dot_nn x (fun i => i3 (edge G a i) (edge G d i) (edge G e i)) r)
      (short_bound h m a d e j)

theorem three_nn (h : Fits s c b) (m : Minimal G x c) (y : Book) :
    0 ≤ avg G x (raw3 s y) := by
  apply nonneg m.nn
  intro a
  apply nonneg m.nn
  intro d
  apply nonneg m.nn
  intro e
  exact local_nn h m a d e (y.three (draw3 G a d e))

theorem edge_tangent (h : Fits s c b) (m : Regular G x c) (a d : V) (r : Nat) :
    0 ≤ pair x fun i => pair x fun j =>
      ((if edge G a d = plus then tangent s r [edge G a i,edge G d i]
        [edge G a j,edge G d j] (edge G i j) else 0 : Int) : ℝ) := by
  by_cases e : edge G a d = plus
  · simp only [e,ite_true]
    exact avg_tangent h m [a,d] (point2 (by rw [e];rfl)) r
  · simp [e,pair]

theorem factor2 (x : Weights V) (f : V → V → ℝ) (u : ℝ)
    (a : 0 ≤ pair x fun i => pair x fun j => f i j) (b : 0 ≤ u) :
    0 ≤ pair x fun i => pair x fun j => f i j * u := by
  simp only [constant_right]
  exact mul_nonneg a b

theorem curve_square (h : Fits s c b) (m : Regular G x c)
    (a d : V) (l : CurvedRows) :
    0 ≤ pair x (fun e => pair x fun f => pair x fun i => pair x fun j =>
      (curvedVal s (draw6 G a d e f i j) l : ℝ)) := by
  induction l with
  | nil => simp [curvedVal,pair]
  | cons u t ih =>
    obtain ⟨r,R⟩ := u
    simp only [curvedVal,draw6,draw5,draw4,draw3,Int.cast_add,Int.cast_mul,expect_add,expect_const]
    apply add_nonneg _ ih
    let val (i j : V) : ℝ :=
      dot (i2 (edge G a i) (edge G d i)) (i2 (edge G a j) (edge G d j)) R
    let score (i j : V) : ℝ :=
      (if edge G a d = plus then tangent s r [edge G a i,edge G d i]
        [edge G a j,edge G d j] (edge G i j) else 0 : Int)
    exact factor2 x val (pair x fun i => pair x fun j => score i j)
      (dot_nn x (fun i => i2 (edge G a i) (edge G d i)) R) (edge_tangent h m a d r)

theorem bend_nn (h : Fits s c b) (m : Regular G x c) (y : Book) :
    0 ≤ avg G x (rawB s y) := by
  apply nonneg m.nn
  intro a
  apply nonneg m.nn
  intro d
  exact curve_square h m a d y.bend

end Moments.Six
end

noncomputable section
namespace Moments.Six
open Finset
variable {V : Type} [Fintype V]

variable {G : Graph V} {x : Weights V} {s : Scale} {c b : ℝ}

theorem lines_nn (h : Fits s c b) (m : Minimal G x c) (a d e f g : V) (l : Lines) :
    0 ≤ pair x (fun i => (lineVal s (draw6 G a d e f g i) l : ℝ)) := by
  induction l with
  | nil => simp [lineVal,pair]
  | cons u t ih =>
    obtain ⟨j,z⟩ := u
    simp only [lineVal,Int.cast_add,Int.cast_mul,Int.cast_natCast,expect_add,expect_const]
    exact add_nonneg (mul_nonneg (by positivity) (long_bound h m a d e f g j)) ih

theorem line_nn (h : Fits s c b) (m : Minimal G x c) (y : Book) :
    0 ≤ avg G x (rawL s y) := by
  apply nonneg m.nn
  intro a
  apply nonneg m.nn
  intro d
  apply nonneg m.nn
  intro e
  apply nonneg m.nn
  intro f
  apply nonneg m.nn
  intro g
  exact lines_nn h m a d e f g (y.line (draw5 G a d e f g))

theorem curves_nn (h : Fits s c b) (m : Regular G x c) (a d e f : V) (l : Curves) :
    0 ≤ pair x (fun i => pair x fun j => (curveVal s (draw6 G a d e f i j) l : ℝ)) := by
  induction l with
  | nil => simp [curveVal,pair]
  | cons u t ih =>
    obtain ⟨p,r,z⟩ := u
    simp only [curveVal,Int.cast_add,Int.cast_mul,Int.cast_natCast,expect_add,expect_const]
    exact add_nonneg (mul_nonneg (by positivity) (tangent_bound h m a d e f r p)) ih

theorem curve_nn (h : Fits s c b) (m : Regular G x c) (y : Book) :
    0 ≤ avg G x (rawC s y) := by
  apply nonneg m.nn
  intro a
  apply nonneg m.nn
  intro d
  apply nonneg m.nn
  intro e
  apply nonneg m.nn
  intro f
  exact curves_nn h m a d e f (y.curve (draw4 G a d e f))

theorem degree_zero (h : Fits s c b) (m : Regular G x c) (y : Book) :
    avg G x (rawD s y) = 0 := by
  simp only [avg,eval,rawD,draw6,Int.cast_mul,expect_const,avg_degree h m,mul_zero]
  simp [pair]

theorem avg_times (G : Graph V) (w : Weights V) (k : Int) (f : Score) :
    avg G w (fun v => k * f v) = k * avg G w f := by
  simp only [avg,eval,Int.cast_mul,expect_const]

theorem formula_nn (h : Fits s c b) (m : Minimal G x c) (y : Book) :
    0 ≤ avg G x (formula s y) := by
  unfold formula
  simp only [avg_add,avg_times,degree_zero h m.toRegular,zero_add]
  have t : (0:ℝ) ≤ s.fac := by unfold Scale.fac;push_cast;positivity
  have q : (0:ℝ) ≤ ((5 * (s.D : Int) : Int) : ℝ) := by push_cast; positivity
  exact add_nonneg (add_nonneg (mul_nonneg q
    (add_nonneg (add_nonneg (line_nn h m y) (one_nn h m y)) (three_nn h m y)))
    (add_nonneg (curve_nn h m.toRegular y) (bend_nn h m.toRegular y)))
    (mul_nonneg t (add_nonneg (add_nonneg (zero_nn G x y) (two_nn G m.nn y))
      (four_nn G m.nn y)))

theorem sound (h : Fits s c b) {y : Book} (ok : Negative (formula s y)) :
    Impossible c := by
  intro W _ D z m
  exact (negative m.orient z m.free m.nn m.unit ok).not_ge (formula_nn h m y)


end Moments.Six
end

/- 6. A lexicographic product and the diagonal correction -/

noncomputable section
namespace Moments.Six
open Finset
variable {V : Type} [Fintype V]

variable {Q : Type} [Fintype Q] {G : Graph V} {H : Graph Q}
    {x : Weights V} {y : Weights Q} {c : ℝ}

def lex (G : Graph V) (H : Graph Q) : Graph (V × Q) :=
  fun i j => G i.1 j.1 ∨ (i.1 = j.1 ∧ H i.2 j.2)

omit [Fintype V] [Fintype Q] in
theorem lex_oriented (o : Oriented G) (p : Oriented H) : Oriented (lex G H) := by
  constructor
  rintro ⟨i,u⟩ ⟨j,v⟩
  simp only [lex]
  rintro (e|⟨rfl,h⟩) (f|⟨a,k⟩)
  · exact o.asymm e f
  · subst j;exact o.loopless _ e
  · exact o.loopless _ f
  · exact p.asymm h k

omit [Fintype V] [Fintype Q] in
theorem lex_free (o : Oriented G) (nt : ¬Triangle G) (nf : ¬Triangle H) :
    ¬Triangle (lex G H) := by
  rintro ⟨⟨i,u⟩,⟨j,v⟩,⟨k,w⟩,a,b,h⟩
  simp only [lex] at a b h
  rcases a with a|⟨rfl,uv⟩ <;> rcases b with b|⟨rfl,vw⟩ <;>
    rcases h with h|⟨e,wu⟩
  · exact nt ⟨_,_,_,a,b,h⟩
  · rw [e] at b; exact o.asymm a b
  · exact o.asymm a h
  · rw [e] at a; exact o.loopless _ a
  · exact o.asymm b h
  · rw [e] at b; exact o.loopless _ b
  · exact o.loopless _ h
  · exact nf ⟨u,v,w,uv,vw,wu⟩

theorem prod_total (hx : total x = 1) (hy : total y = 1) : total (prodW x y) = 1 := by
  unfold total at *
  rw [Fintype.sum_prod_type]
  simp only [prodW,← mul_sum,hy,mul_one,hx]

theorem lex_step (o : Oriented G) (H : Graph Q) (x : Weights V) (hy : total y = 1)
    (i : V) (u : Q) :
    step (lex G H) (prodW x y) (i,u) = step G x i + x i * step H y u := by
  classical
  have eq (j : V) (v : Q) :
      bit (lex G H (i,u) (j,v)) = bit (G i j) + bit (i = j) * bit (H u v) := by
    by_cases e : i = j
    · subst j;simp [lex,o.loopless i]
    · simp [lex,e]
  unfold step
  rw [Fintype.sum_prod_type]
  simp_rw [eq]
  have sub (j : V) : (∑ v, (bit (G i j) + bit (i = j) * bit (H u v)) *
      prodW x y (j,v)) = bit (G i j) * x j * total y + bit (i = j) * (x j * step H y u) := by
    unfold total step
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    simp only [prodW]
    ring
  simp_rw [sub,hy,mul_one]
  rw [sum_add_distrib]
  simp [bit,ite_mul,step]

def Upper (c : ℝ) : Prop :=
  ∀ {Q : Type} [Fintype Q] {H : Graph Q} {y : Weights Q},
    Oriented H → ¬Triangle H → 0 ≤ y → total y = 1 → ∃ j, step H y j < c

theorem decrease (o : Oriented G) (nt : ¬Triangle G) (hx : 0 ≤ x) (norm : total x = 1)
    {δ : ℝ} (hd : 0 < δ) (wide : ∀ i, c * (1 - x i) + δ ≤ step G x i)
    {d : ℝ} (dc : d ≤ c) (e : Upper d) : Upper (d - δ) := by
  intro W _ D z p nf hz ht
  obtain ⟨⟨i,j⟩,h⟩ := e (y := prodW x z) (lex_oriented o p) (lex_free o nt nf)
    (fun v => mul_nonneg (hx v.1) (hz v.2)) (prod_total norm ht)
  rw [lex_step o D x ht] at h
  have hi : x i ≤ 1 := by
    rw [← norm]
    exact single_le_sum (f := x) (fun k _ => hx k) (mem_univ i)
  have low : step D z j ≤ c := by
    by_contra! a
    linarith only [h,wide i,hd,dc,mul_le_mul_of_nonneg_left a.le (hx i)]
  exact ⟨j,by linarith only [h,wide i,mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr low)]⟩

theorem diagonal (h : Upper c) (o : Oriented G) (nt : ¬Triangle G)
    (hx : 0 ≤ x) (norm : total x = 1) :
    ∃ i, step G x i ≤ c * (1 - x i) := by
  by_contra! strict
  obtain ⟨j,_⟩ := h o nt hx norm
  let g := fun i => step G x i - c * (1 - x i)
  obtain ⟨k,_,hk⟩ := exists_min_image univ g ⟨j,mem_univ j⟩
  have hd : 0 < g k := sub_pos.mpr (strict k)
  have wide (i) : c * (1 - x i) + g k ≤ step G x i :=
    by linarith only [show g k ≤ step G x i - c * (1 - x i) from hk i (mem_univ i)]
  have all (n : ℕ) : Upper (c - n * g k) := by
    induction n with
    | zero => rw [Nat.cast_zero,zero_mul,sub_zero];exact h
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← sub_sub]
      exact decrease o nt hx norm hd wide (sub_le_self _ (by positivity)) ih
  obtain ⟨n,hn⟩ := exists_nat_gt (c / g k)
  obtain ⟨i,hi⟩ := all n o nt hx norm
  linarith only [hi,(div_lt_iff₀ hd).mp hn,show 0 ≤ step G x i from step_nonneg G hx i]

theorem weighted (h : Upper c) (o : Oriented G) (nt : ¬Triangle G)
    (hx : 0 ≤ x) (pos : 0 < total x) :
    ∃ i, step G x i ≤ c * (total x - x i) := by
  let y := fun i => (total x)⁻¹ * x i
  have norm : total y = 1 := by
    unfold total y
    rw [← mul_sum]
    exact inv_mul_cancel₀ pos.ne'
  obtain ⟨i,low⟩ := diagonal h o nt (x := y)
    (fun i => mul_nonneg (inv_nonneg.mpr pos.le) (hx i)) norm
  unfold y at low
  rw [step_scale,inv_mul_eq_div,inv_mul_eq_div] at low
  field_simp at low
  exact ⟨i,by linarith⟩

open Classical in
def valency (G : Graph V) (i : V) : ℕ := #{j | G i j}

theorem count [Nonempty V] (h : Upper c) (o : Oriented G) (nt : ¬Triangle G) :
    ∃ i, (valency G i : ℝ) ≤ c * ((Fintype.card V : ℝ) - 1) := by
  classical
  have he : total (fun _ : V => 1) = Fintype.card V := by simp [total]
  have pos : 0 < total (fun _ : V => 1) := by
    rw [he];exact_mod_cast Fintype.card_pos
  obtain ⟨i,hi⟩ := weighted h o nt (fun _ => zero_le_one) pos
  have e : step G (fun _ => 1) i = valency G i := by
    simp [valency,step,bit]
  rw [he,e] at hi
  exact ⟨i,hi⟩

theorem triangle_of_high [Nonempty V] (h : Upper c) (o : Oriented G)
    (d : ∀ i, c * ((Fintype.card V : ℝ) - 1) < valency G i) : Triangle G := by
  by_contra nt
  obtain ⟨v,hv⟩ := count h o nt
  exact (d v).not_ge hv


end Moments.Six
end

/- 8. Exact integer arithmetic for whole rows of dot products -/

namespace Moments.Six
namespace Wire

/-- The base is 2^96. Entries in the original rows are translated by 2^42.
    Dot products are translated by 2^95. -/
def base : Nat := 79228162514264337593543950336
def bias : Int := 4398046511104
def margin : Int := 39614081257132168796771975168

def high (r j : Nat) : Nat := r >>> (96 * j)
def lane (r j : Nat) : Nat := high r j % base
def value (r j : Nat) : Int := (lane r j : Int) - bias
def rep : Nat → Nat
  | 0 => 0
  | k+1 => 1 + base * rep k

def cross (i j n : Nat) : List Nat → Int
  | [] => 0
  | r :: rs => value r i * ((high r j : Int) - bias * rep (n - j)) + cross i j n rs

def inner (i j n : Nat) (rs : List Nat) : Int :=
  margin * rep (n - j) + cross i j n rs

def whole (i : Nat) (R : Nat) : List Nat → Int
  | [] => 0
  | r :: rs => value r i * ((r : Int) - bias * R) + whole i R rs

def soundRow (r : Nat) : Nat → Bool
  | 0 => true
  | k+1 => decide (lane r k < 8796093022208) && soundRow r k

def checkCols (rs : List Nat) (R : Nat) (out : Nat → Nat) : Nat → Bool
  | 0 => true
  | k+1 => decide ((out k : Int) = margin * R + whole k R rs) && checkCols rs R out k

def checked (n : Nat) (rs : List Nat) (out : Nat → Nat) : Bool :=
  decide (rs.length ≤ 512) && rs.all (fun r => soundRow r n) &&
    checkCols rs (rep n) out n

theorem step (r j : Nat) : (high r j : Int) = lane r j + (base : Int) * high r (j+1) := by
  have e : high r (j+1) = high r j / base := by
    unfold high
    rw [Nat.mul_succ,Nat.shiftRight_add,Nat.shiftRight_eq_div_pow (r >>> _)]
    rfl
  rw [e]
  exact_mod_cast (Nat.mod_add_div (high r j) base).symm

theorem rep_step {j n : Nat} (h : j < n) :
    (rep (n-j) : Int) = 1 + (base : Int) * rep (n-(j+1)) := by
  rw [show n-j = n-(j+1)+1 by omega,rep]
  push_cast
  rfl

theorem cross_step (i j n : Nat) (hj : j < n) (rs : List Nat) :
    cross i j n rs = dot i j (rs.map value) + (base : Int) * cross i (j+1) n rs := by
  induction rs with
  | nil => simp [cross,dot]
  | cons r rs ih =>
    rw [cross,cross,List.map_cons,dot,ih,step r j,rep_step hj]
    unfold value
    ring

theorem inner_step (i j n : Nat) (hj : j < n) (rs : List Nat) :
    inner i j n rs = margin + dot i j (rs.map value) + (base : Int) * inner i (j+1) n rs := by
  unfold inner
  rw [cross_step _ _ _ hj,rep_step hj]
  ring

theorem start (i n : Nat) (rs : List Nat) :
    inner i 0 n rs = margin * rep n + whole i (rep n) rs := by
  unfold inner
  rw [Nat.sub_zero]
  congr 1
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [cross,whole,ih,Nat.sub_zero]
    simp [high]

theorem bound {r n : Nat} (ok : soundRow r n = true) (j : Nat) (hj : j < n) :
    |value r j| ≤ bias := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [soundRow,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with e|rfl
    · exact ih ok.2 e
    unfold value bias
    rw [abs_le]
    omega

theorem estimate {n : Nat} {rs : List Nat}
    (ok : rs.all (fun r => soundRow r n) = true)
    {i j : Nat} (hi : i < n) (hj : j < n) :
    |dot i j (rs.map value)| ≤ rs.length * (bias * bias) := by
  induction rs with
  | nil => simp [dot]
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [List.map_cons,dot,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm (_ * (bias * bias))]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih ok.2))
    rw [abs_mul]
    exact mul_le_mul (bound ok.1 i hi) (bound ok.1 j hj) (abs_nonneg _) (by decide)


variable {rs : List Nat} {n : Nat} {out : Nat → Nat}

theorem tight (ok : checked n rs out = true) {i j : Nat} (hi : i < n) (hj : j < n) :
    0 ≤ margin + dot i j (rs.map value) ∧ margin + dot i j (rs.map value) < (base : Int) := by
  rw [checked,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  have a := estimate ok.1.2 hi hj
  have z : (rs.length : Int) ≤ 512 := by exact_mod_cast ok.1.1
  rw [abs_le] at a
  unfold margin base
  unfold bias at a
  omega

theorem colValid {R : Nat} (ok : checkCols rs R out n = true) {i : Nat} (hi : i < n) :
    (out i : Int) = margin * R + whole i R rs := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checkCols,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with e|rfl
    · exact ih ok.2 e
    exact ok.1

theorem exactHigh (ok : checked n rs out = true) {i j : Nat} (hi : i < n) (hj : j ≤ n) :
    (high (out i) j : Int) = inner i j n rs := by
  induction j with
  | zero =>
    rw [checked,Bool.and_eq_true] at ok
    simpa [high,start] using colValid ok.2 hi
  | succ j ih =>
    have pos : j < n := hj
    have prev := ih pos.le
    rw [inner_step i j n pos rs] at prev
    have next : high (out i) (j+1) = high (out i) j / base := by
      unfold high
      rw [Nat.mul_succ,Nat.shiftRight_add,Nat.shiftRight_eq_div_pow (out i >>> _)]
      rfl
    have h := tight ok hi pos
    rw [next,Int.natCast_ediv,prev,Int.add_mul_ediv_left _ _ (by decide : (base:Int) ≠ 0),
      Int.ediv_eq_zero_of_lt h.1 h.2,zero_add]

def gram (out : Nat → Nat) (i j : Nat) : Int := (lane (out i) j : Int) - margin

theorem read (ok : checked n rs out = true) {i j : Nat} (hi : i < n) (hj : j < n) :
    gram out i j = dot i j (rs.map value) := by
  have q := step (out i) j
  rw [exactHigh ok hi hj.le,exactHigh ok hi (show j+1 ≤ n from hj),inner_step i j n hj] at q
  unfold gram
  omega

structure Square (n : Nat) where
  rows : Rows
  mat : Gram
  correct : ∀ i j, i < n → j < n → mat i j = dot i j rows

def make (n : Nat) (rs : List Nat) (out : Nat → Nat) (ok : checked n rs out = true) :
    Square n := ⟨rs.map value, gram out, fun _ _ hi hj => read ok hi hj⟩


def empty (n : Nat) : Square n := ⟨[], fun _ _ => 0, fun _ _ _ _ => rfl⟩


end Wire
end Moments.Six

/- 9. Evaluating the score with the packed matrices -/

namespace Moments.Six
namespace Wire

structure Grid where
  degree : W5 → Int
  line : W5 → Lines
  curve : W4 → Curves
  zero : Square 27
  one : Square 27
  two : Arc → Square 243
  three : W3 → List (Short × Square 27)
  four : W4 → Square 81
  bend : List (Nat × Square 9)

def Grid.book (g : Grid) : Book where
  degree := g.degree
  line := g.line
  curve := g.curve
  zero := g.zero.rows
  one := g.one.rows
  two := fun a => (g.two a).rows
  three := fun t => (g.three t).map (fun v => (v.1,v.2.rows))
  four := fun q => (g.four q).rows
  bend := g.bend.map (fun v => (v.1,v.2.rows))

theorem b2 (a b : Arc) : i2 a b < 9 := by
  unfold i2
  have := digit_le a
  have := digit_le b
  omega

theorem b3 (a b c : Arc) : i3 a b c < 27 := by
  unfold i3
  have := digit_le a
  have := b2 b c
  omega

theorem b4 (a b c d : Arc) : i4 a b c d < 81 := by
  unfold i4
  have := digit_le a
  have := b3 b c d
  omega

theorem b5 (a b c d e : Arc) : i5 a b c d e < 243 := by
  unfold i5
  have := digit_le a
  have := b4 b c d e
  omega

theorem here (s : Scale) (w : W6) (l : List (Short × Square 27)) :
    quickLocal s w (l.map (fun v => (v.1,v.2.mat))) =
      localVal s w (l.map (fun v => (v.1,v.2.rows))) := by
  induction l with
  | nil => rfl
  | cons a b ih =>
    obtain ⟨j,u⟩ := a
    simp only [List.map_cons,quickLocal,localVal,ih,u.correct _ _ (b3 _ _ _) (b3 _ _ _)]

theorem bendHere (s : Scale) (w : W6) (l : List (Nat × Square 9)) :
    quickCurve s w (l.map (fun v => (v.1,v.2.mat))) =
      curvedVal s w (l.map (fun v => (v.1,v.2.rows))) := by
  induction l with
  | nil => rfl
  | cons a b ih =>
    obtain ⟨j,u⟩ := a
    simp only [List.map_cons,quickCurve,curvedVal,ih,u.correct _ _ (b2 _ _) (b2 _ _)]

def Grid.fast (s : Scale) (g : Grid) : Score :=
  (combine s g.book ⟨g.zero.mat⟩ ⟨g.one.mat⟩
    ⟨fun a => ⟨(g.two a).mat⟩⟩
    ⟨fun t => (g.three t).map (fun v => (v.1,v.2.mat))⟩
    ⟨fun q => ⟨(g.four q).mat⟩⟩
    (g.bend.map (fun v => (v.1,v.2.mat)))).get

theorem Grid.correct (s : Scale) (g : Grid) : g.fast s = formula s g.book := by
  funext w
  simp only [Grid.fast,combine,here,bendHere,Square.correct _ _ _ (b3 _ _ _) (b3 _ _ _),
    Square.correct _ _ _ (b4 _ _ _ _) (b4 _ _ _ _),
    Square.correct _ _ _ (b5 _ _ _ _ _) (b5 _ _ _ _ _)]
  rfl


end Wire
end Moments.Six

/- 10. Checking permutations and proving coverage -/

namespace Moments.Six
namespace Wire
open Arc

/-- Each hint is either a rank-decreasing permutation or a position in
    a binary tree. The two lists of patterns need not be irredundant. -/
inductive Roster (α : Type) where
  | tip (a : α)
  | fork (l r : Roster α)

variable {α : Type}

def Roster.fetch : Roster α → Nat → α
  | .tip a, _ => a
  | .fork l r, i => if i%2 = 0 then l.fetch (i/2) else r.fetch (i/2)

def Roster.All (p : α → Prop) : Roster α → Prop
  | .tip a => p a
  | .fork l r => l.All p ∧ r.All p

theorem Roster.use {p : α → Prop} {r : Roster α} (h : r.All p) (k : Nat) : p (r.fetch k) := by
  induction r generalizing k with
  | tip a => exact h
  | fork a b ha hb =>
    rw [All] at h
    rw [fetch]
    split
    · exact ha h.1 _
    exact hb h.2 _

def same3 (u v : W3) : Bool := decide (u.a = v.a) && decide (u.b = v.b) && decide (u.c = v.c)
def same4 (u v : W4) : Bool := same3 u.p v.p && decide (u.d = v.d) &&
  decide (u.e = v.e) && decide (u.f = v.f)
def same5 (u v : W5) : Bool := same4 u.p v.p && decide (u.g = v.g) &&
  decide (u.h = v.h) && decide (u.i = v.i) && decide (u.j = v.j)
def same6 (u v : W6) : Bool := same5 u.p v.p && decide (u.k = v.k) &&
  decide (u.l = v.l) && decide (u.m = v.m) && decide (u.n = v.n) && decide (u.o = v.o)

theorem same3_ok (u v : W3) : same3 u v = true ↔ u = v := by
  cases u; cases v; simp [same3,and_assoc]
theorem same4_ok (u v : W4) : same4 u v = true ↔ u = v := by
  cases u; cases v; simp [same4,same3_ok,and_assoc]
theorem same5_ok (u v : W5) : same5 u v = true ↔ u = v := by
  cases u; cases v; simp [same5,same4_ok,and_assoc]
theorem same6_ok (u v : W6) : same6 u v = true ↔ u = v := by
  cases u; cases v; simp [same6,same5_ok,and_assoc]

def test5 (h : W5 → Nat) (r : Roster W5) (v : W5) : Bool :=
  !v.ok || if h v < 120 then !(tiny h v) else same5 v (r.fetch (h v - 120))

def test6 (h : W6 → Nat) (r : Roster W6) (w : W6) : Bool :=
  !w.ok || if h w < 720 then decide (rank6 (full (h w) w) < rank6 w)
    else same6 w (r.fetch (h w - 720))

def Good (s : Score) (w : W6) : Prop := S6 s w < 0

theorem coverArc {f : Arc → Bool} (h : ∀ a, f a = true) : allA f = true := by
  simp [allA,h]

theorem sufficient {h : W5 → Nat} {k : W6 → Nat} {r : Roster W5} {t : Roster W6}
    {s : Score} (a : scan (test5 h r) = true)
    (b : r.All (fun v => tips v (test6 k t) = true)) (c : t.All (Good s)) :
    Negative s := by
  apply cover (hint := h) (pick := k)
  have all_of {p : W5 → Bool} (good : ∀ v, p v = true) : scan p = true := by
    unfold scan
    iterate 10 (apply coverArc; intro)
    exact good _
  have ext_of {p : W6 → Bool} (v : W5) (good : ∀ w, w.p = v → p w = true) :
      tips v p = true := by
    unfold tips
    iterate 5 (apply coverArc; intro)
    exact good _ rfl
  apply all_of
  intro v
  by_cases hv : v.ok = true
  · by_cases hm : tiny h v = true
    · simp only [hv,hm,Bool.not_true,Bool.false_or]
      have sel := scan_spec a v
      simp [test5,hv,hm,same5_ok] at sel
      have d : tips v (test6 k t) = true := by
        rw [sel.2]; exact Roster.use b _
      apply ext_of
      intro w e
      have h' := tips_spec w (p := test6 k t) (e.symm ▸ d)
      by_cases he : w.ok = true
      · simp only [succeeds,he,Bool.not_true,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq]
        simp only [test6,he,Bool.not_true,Bool.false_or] at h'
        split at h'
        · exact .inl (of_decide_eq_true h')
        right
        have lt := Roster.use c (k w - 720)
        rw [← (same6_ok _ _).mp h'] at lt
        exact lt
      simp [succeeds,he]
    simp [hm]
  simp [hv]


def section5 (p : W5 → Bool) (a b c d e : Arc) : Bool :=
  allA fun f => allA fun g => allA fun h => allA fun i => allA fun j =>
    p ⟨⟨⟨a,b,c⟩,d,e,f⟩,g,h,i,j⟩

theorem merge {p : Arc → Prop} (x : p gap) (y : p plus) (z : p minus) :
    ∀ i, p i := by intro i; cases i <;> assumption

theorem join5 {p : W5 → Bool}
    (h : ∀ a b c d e, section5 p a b c d e = true) : scan p = true := by
  unfold scan
  iterate 5 (apply coverArc; intro)
  exact h _ _ _ _ _



end Wire
end Moments.Six

end

/- Axiom reports -/
#print axioms Moments.Six.Impossible.degree
#print axioms Moments.Six.Region.linear
#print axioms Moments.Six.Region.quadratic
#print axioms Moments.Six.cover
#print axioms Moments.Six.formula_nn
#print axioms Moments.Six.sound
#print axioms Moments.Six.weighted
#print axioms Moments.Six.count
#print axioms Moments.Six.triangle_of_high
#print axioms Moments.Six.Wire.read
#print axioms Moments.Six.Wire.Grid.correct
#print axioms Moments.Six.Wire.sufficient
