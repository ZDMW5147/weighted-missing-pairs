module

public import SixTheory
public import Mathlib.Tactic.DeriveFintype

/-
Pass from the integer signs to a uniform strict bound by a rational
perturbation. This uses the finiteness of the pattern type only.
-/

@[expose] public section
set_option autoImplicit false

namespace Moments.Six
namespace Slack
open Arc

def grow (k : Nat) (s : Scale) : Scale := ⟨k*s.D,k*s.T-1,k*s.B⟩
def bump (s : Scale) : Scale := ⟨s.D,s.T-1,s.B⟩
def stretch (k : Nat) (q : Curves) : Curves := q.map fun t => (t.1,k*t.2.1,t.2.2)
def raise (k : Nat) (q : CurvedRows) : CurvedRows := q.map fun t => (k*t.1,t.2)
def move (k : Nat) (z : Book) : Book :=
  {z with curve := fun q => stretch k (z.curve q), bend := raise k z.bend}

def A (k : Nat) (x y z : Int) : Prop := x = k * y + (z - y)
def Q (k : Nat) (x y z : Int) : Prop := x = k * (k * y + (z - y))

variable {k : Nat} {s : Scale}

theorem A.add {a b c x y z} (e : A k a b c) (f : A k x y z) : A k (a+x) (b+y) (c+z) := by
  unfold A at *
  rw [e,f]
  ring

theorem A.mul {a b c} (t : Int) (e : A k a b c) : A k (t*a) (t*b) (t*c) := by
  unfold A at *
  rw [e]
  ring

theorem Q.add {a b c x y z} (e : Q k a b c) (f : Q k x y z) : Q k (a+x) (b+y) (c+z) := by
  unfold Q at *
  rw [e,f]
  ring

theorem Q.mul {a b c} (t : Int) (e : Q k a b c) : Q k (t*a) (t*b) (t*c) := by
  unfold Q at *
  rw [e]
  ring

theorem zeroA : A k 0 0 0 := by simp [A]
theorem zeroQ : Q k 0 0 0 := by simp [Q]

variable (hp : 0 < k) (ht : 0 < s.T)
include hp ht

theorem degree (e : Arc) :
    A k (deg (grow k s) e) (deg s e) (deg (bump s) e) := by
  have a : 1 ≤ k * s.T := Nat.mul_pos hp ht
  unfold deg A
  simp only [grow,bump,Int.natCast_sub a,Int.natCast_sub ht,Int.natCast_mul,Int.natCast_one]
  split <;> ring

theorem lin (l : List Arc) :
    A k (linear (grow k s) l) (linear s l) (linear (bump s) l) := by
  have a : 1 ≤ k * s.T := Nat.mul_pos hp ht
  unfold linear A
  simp only [grow,bump,Int.natCast_sub a,Int.natCast_sub ht,Int.natCast_mul,Int.natCast_one]
  split <;> split <;> ring

theorem quad (r : Nat) (l m : List Arc) (e : Arc) :
    Q k (tangent (grow k s) (k*r) l m e) (tangent s r l m e)
      (tangent (bump s) r l m e) := by
  have a : 1 ≤ k * s.T := Nat.mul_pos hp ht
  unfold tangent Q
  simp only [grow,bump,Int.natCast_sub a,Int.natCast_sub ht,Int.natCast_mul,Int.natCast_one]
  split <;> ring

theorem short (u : Short) (t : W3) (j l m : Arc) :
    A k (u.val (grow k s) t j l m) (u.val s t j l m) (u.val (bump s) t j l m) := by
  cases u <;> simp only [Short.val] <;> split <;> first | exact lin hp ht _ | exact zeroA

theorem long (u : Long) (w : W6) :
    A k (u.val (grow k s) w) (u.val s w) (u.val (bump s) w) := by
  cases u with
  | short j => exact short hp ht j _ _ _ _
  | _ => simp only [Long.val]; split <;> first | exact lin hp ht _ | exact zeroA

theorem choose (r : Nat) (b : Bool) (w : W6) :
    Q k (chooseQ (grow k s) (k*r) b w) (chooseQ s r b w) (chooseQ (bump s) r b w) := by
  cases b <;> simp only [chooseQ,Bool.false_eq_true,ite_true,ite_false] <;>
    split <;> first | exact quad hp ht _ _ _ _ | exact zeroQ


theorem listLin (m : Lines) (w : W6) :
    A k (lineVal (grow k s) w m) (lineVal s w m) (lineVal (bump s) w m) := by
  induction m with
  | nil => exact zeroA
  | cons a m ih =>
    obtain ⟨j,v⟩ := a
    exact A.add (A.mul _ (long hp ht j w)) ih

theorem listQuad (m : Curves) (w : W6) :
    Q k (curveVal (grow k s) w (stretch k m)) (curveVal s w m) (curveVal (bump s) w m) := by
  induction m with
  | nil => exact zeroQ
  | cons a m ih =>
    obtain ⟨j,r,v⟩ := a
    exact Q.add (Q.mul _ (choose hp ht r j w)) ih

theorem listLoc (m : LocalRows) (w : W6) :
    A k (localVal (grow k s) w m) (localVal s w m) (localVal (bump s) w m) := by
  induction m with
  | nil => exact zeroA
  | cons a m ih =>
    obtain ⟨j,r⟩ := a
    simp only [localVal]
    exact A.add (A.mul _ (short hp ht j _ _ _ _)) ih

theorem listBend (m : CurvedRows) (w : W6) :
    Q k (curvedVal (grow k s) w (raise k m)) (curvedVal s w m) (curvedVal (bump s) w m) := by
  induction m with
  | nil => exact zeroQ
  | cons a m ih =>
    obtain ⟨r,v⟩ := a
    change Q k (curvedVal (grow k s) w ((k*r,v)::raise k m)) _ _
    simp only [curvedVal]
    apply Q.add _ ih
    apply Q.mul
    split
    · exact quad hp ht _ _ _ _
    exact zeroQ

omit hp ht in
theorem convertA {a b c} (v : A k a b c) :
    Q k (5 * ((grow k s).D : Int) * a) (5 * (s.D : Int) * b) (5 * ((bump s).D : Int) * c) := by
  unfold A at v
  simp only [Q,grow,bump,Int.natCast_mul,v]
  ring

omit hp ht in
theorem convertQ (t : Int) :
    Q k ((grow k s).fac * t) (s.fac * t) ((bump s).fac * t) := by
  simp only [Q,Scale.fac,grow,bump,Int.natCast_mul]
  ring

theorem transform (y : Book) (w : W6) :
    Q k (formula (grow k s) (move k y) w) (formula s y w) (formula (bump s) y w) := by
  apply Q.add _ (convertQ _)
  apply Q.add
  · apply convertA
    apply A.add _ (listLoc hp ht (y.three _) w)
    apply A.add _ (A.mul _ (lin hp ht [w.k]))
    exact A.add (A.mul _ (degree hp ht w.k)) (listLin hp ht _ w)
  exact Q.add (listQuad hp ht _ w) (listBend hp ht _ w)

set_option maxHeartbeats 1400000 in
theorem transform6 (y : Book) (w : W6) :
    Q k (S6 (formula (grow k s) (move k y)) w) (S6 (formula s y) w)
      (S6 (formula (bump s) y) w) := by
  have h2 (u : W6) : Q k (S2 (formula (grow k s) (move k y)) u)
      (S2 (formula s y) u) (S2 (formula (bump s) y) u) :=
    Q.add (transform hp ht y u) (transform hp ht y (x2 u))
  have h3 (u : W6) : Q k (S3 (formula (grow k s) (move k y)) u)
      (S3 (formula s y) u) (S3 (formula (bump s) y) u) := by
    simp only [S3]
    exact (Q.add (Q.add (h2 u) (h2 (x3 u))) (h2 (x3 (x3 u))))
  have h4 (u : W6) : Q k (S4 (formula (grow k s) (move k y)) u)
      (S4 (formula s y) u) (S4 (formula (bump s) y) u) := by
    simp only [S4]
    exact (Q.add (Q.add (Q.add (h3 u) (h3 (x4 u))) (h3 (x4 (x4 u)))) (h3 (x4 (x4 (x4 u)))))
  have h5 (u : W6) : Q k (S5 (formula (grow k s) (move k y)) u)
      (S5 (formula s y) u) (S5 (formula (bump s) y) u) := by
    simp only [S5]
    exact (Q.add (Q.add (Q.add (Q.add (h4 u) (h4 (x5 u))) (h4 (x5 (x5 u)))) (h4 (x5 (x5 (x5 u))))) (h4 (x5 (x5 (x5 (x5 u))))))
  simp only [S6]
  exact (Q.add (Q.add (Q.add (Q.add (Q.add (h5 w) (h5 (x6 w))) (h5 (x6 (x6 w)))) (h5 (x6 (x6 (x6 w))))) (h5 (x6 (x6 (x6 (x6 w)))))) (h5 (x6 (x6 (x6 (x6 (x6 w)))))))



omit hp ht

deriving instance Fintype for Arc
deriving instance Fintype for W3
deriving instance Fintype for W4
deriving instance Fintype for W5
deriving instance Fintype for W6

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem gap {y : Book} (ok : Negative (formula s y)) (positive : 0 < s.T) :
    ∃ m : Nat, 2 ≤ m ∧ Negative (formula (grow m s) (move m y)) := by
  classical
  let h := fun w : W6 => S6 (formula (bump s) y) w - S6 (formula s y) w
  obtain ⟨v,hv⟩ := (Set.finite_range h).bddAbove
  let m := 2 + v.toNat
  have hm : 2 ≤ m := by unfold m; omega
  refine ⟨m,hm,?_⟩
  intro w hw
  have hp : 0 < m := by omega
  have t := transform6 hp positive y w
  unfold Q at t
  rw [t]
  apply mul_neg_of_pos_of_neg (by exact_mod_cast hp)
  have e : h w < m := by
    have k : h w ≤ v := hv (Set.mem_range_self w)
    unfold m
    omega
  have a : S6 (formula s y) w ≤ -1 := by have := ok w hw; omega
  have t' := mul_le_mul_of_nonneg_left a (show 0 ≤ (m:Int) by omega)
  unfold h at e
  omega



noncomputable section
variable {c b : ℝ}

/-- A uniform improvement from the finite integer slack. -/
theorem uniform (h : Fits s c b) (hc : 0 < c) {y : Book}
    (ok : Negative (formula s y)) : ∃ r : ℝ, 0 < r ∧ r < c ∧ Upper r := by
  have pos : 0 < s.T := by
    have z : 0 < (s.T : ℝ) := h.degree.symm ▸ mul_pos h.positive hc
    exact_mod_cast z
  obtain ⟨m,hm,e⟩ := gap ok pos
  have a : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have mt : 2 ≤ m * s.T := hm.trans (Nat.le_mul_of_pos_right _ pos)
  have inc : 0 < ((grow m s).D : ℝ) := by
    simp only [grow,Nat.cast_mul]
    exact mul_pos a h.positive
  let r : ℝ := (grow m s).T / ((grow m s).D : ℝ)
  have rp : 0 < r := by
    apply div_pos _ inc
    exact_mod_cast (show 0 < (grow m s).T by unfold grow; dsimp; omega)
  have rr : r < c := by
    apply (div_lt_iff₀ inc).mpr
    simp only [grow,Nat.cast_sub (by omega : 1 ≤ m * s.T),Nat.cast_mul,Nat.cast_one,h.degree]
    linarith
  have h' : Fits (grow m s) r b := by
    refine ⟨inc,?_,?_,rr.le.trans h.order⟩
    · exact (mul_div_cancel₀ _ inc.ne').symm
    · simp only [grow,Nat.cast_mul,h.old]
      ring
  refine ⟨r,rp,rr,?_⟩
  intro W _ D z o nt hn norm
  exact Impossible.degree (sound h' e) rp o nt hn norm

theorem open_degree {V : Type} [Fintype V] [Nontrivial V] {G : Graph V}
    (h : ∃ r : ℝ, 0 < r ∧ r < c ∧ Upper r) (o : Oriented G) (nt : ¬Triangle G) :
    ∃ i, (valency G i : ℝ) < c * ((Fintype.card V : ℝ) - 1) := by
  obtain ⟨_,_,lo,q⟩ := h
  obtain ⟨i,hi⟩ := count q o nt
  have pos : (1 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.one_lt_card
  exact ⟨i,hi.trans_lt (mul_lt_mul_of_pos_right lo (sub_pos.mpr pos))⟩

open Finset
theorem open_weighted {V : Type} [Fintype V] {G : Graph V} {x : Weights V}
    (h : ∃ r : ℝ, 0 < r ∧ r < c ∧ Upper r) (o : Oriented G) (nt : ¬Triangle G) (hx : 0 ≤ x)
    (two : ∃ i j, i ≠ j ∧ 0 < x i ∧ 0 < x j) :
    ∃ i, 0 < x i ∧ step G x i < c * (total x - x i) := by
  classical
  obtain ⟨i,j,ij,hi,hj⟩ := two
  have pos : 0 < total x := sum_pos' (fun v _ => hx v) ⟨i,mem_univ _,hi⟩
  let p := fun v => 0 < x v
  have hz (v : V) (e : ¬p v) : x v = 0 := le_antisymm (not_lt.mp e) (hx v)
  have st : total (fun v : {v // p v} => x v) = total x := sum_sub_zero p x hz
  obtain ⟨r,_,lo,q⟩ := h
  obtain ⟨v,hv⟩ := weighted q (o.induce p) (mt Triangle.lift nt) (fun u => hx u.val)
    (st.symm ▸ pos)
  rw [st,step_sub_zero G p x hz] at hv
  have diff : 0 < total x - x v := by
    unfold total
    rw [← sum_erase_eq_sub (mem_univ (v:V))]
    apply sum_pos' (fun u _ => hx u)
    by_cases e : i = (v:V)
    · exact ⟨j,mem_erase.mpr ⟨e ▸ ij.symm,mem_univ _⟩,hj⟩
    exact ⟨i,mem_erase.mpr ⟨e,mem_univ _⟩,hi⟩
  exact ⟨v,v.property,hv.trans_lt (mul_lt_mul_of_pos_right lo diff)⟩

end


end Slack
end Moments.Six

end

/- Axiom reports -/
#print axioms Moments.Six.Slack.gap
#print axioms Moments.Six.Slack.uniform
#print axioms Moments.Six.Slack.open_weighted
#print axioms Moments.Six.Slack.open_degree
