import Pairs
namespace SemimagicAsymptotic
open Finset
variable {n m b D e : ℕ}

abbrev IM (n : ℕ) := Mat n ℤ
def reduce (m : ℕ) (X : IM n) : Square m n := fun i j => X i j
def normCap (X : IM n) (d : ℕ) := Cap (fun i j => |X i j|) (d:ℤ)
lemma regReduce (X : IM n) (h : Reg X 0) : Reg (reduce b X) 0 := by
  intro l
  have E := congrArg (fun z : ℤ => (z : ZMod b)) (h l)
  simpa only [reduce,line,Int.cast_sum,Int.cast_zero] using E

lemma smallLift [NeZero b] (A : Square b n) (h : Reg A 0) :
    ∃ X : IM n, Reg X 0 ∧ reduce b X = A ∧
      (∀ i j, |X i j| < (b:ℤ)) ∧ (∀ i j, A i j = 0 → X i j = 0) := by
  have bp : 0 < b := NeZero.pos _
  let R := fun i j => (A i j).val
  have margins (l : Ln n) : ∃ k, line l R = b*k := by
    apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [line,R,Nat.cast_sum,ZMod.natCast_zmod_val]
    exact h l
  choose k hk using margins
  obtain ⟨H,r,hr,hc,_,_⟩ := round_matrix (fun (_ _ : Fin n) => ()) R b bp
    (fun i => k (.inl i)) (fun i => k (.inr i)) (fun i => hk (.inl i)) (fun i => hk (.inr i))
  have hH : ∀ l, line l H = k l := by
    intro l; cases l with | inl i => exact hr i | inr i => exact hc i
  let X : IM n := fun i j => R i j - (b:ℤ)*H i j
  have K (i j) : |X i j| < (b:ℤ) ∧ (A i j = 0 → X i j = 0) := by
    have lt : R i j < b := ZMod.val_lt _
    have y := (r i j).2
    rw [Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt] at y
    have zero : A i j = 0 → R i j = 0 := fun e => by simp [R,e]
    rw [abs_lt]; unfold X
    split at y
    · have E : H i j = 0 := by omega
      rw [E, Nat.cast_zero,mul_zero,sub_zero];omega
    · have nz : A i j ≠ 0 := fun h => by have := zero h; omega
      simp only [nz, false_implies, and_true]
      rcases (show H i j=0 ∨ H i j=1 by omega) with e|e <;> rw [e] <;>
        simp only [Nat.cast_zero,Nat.cast_one,mul_zero,mul_one] <;> omega
  refine ⟨X,?_,?_,fun i j => (K i j).1,fun i j => (K i j).2⟩
  · intro l
    have E := hk l
    have F := hH l
    unfold line at *
    simp only [X,sum_sub_distrib,← mul_sum,← Nat.cast_sum,E,F,Nat.cast_mul,sub_self]
  · funext i j
    simp [reduce,X,R,ZMod.natCast_zmod_val]

lemma extract [NeZero b] (T X : IM n) (ht : Reg T 0) (hx : Reg X 0)
    (he : reduce b T = reduce b X) :
    ∃ Y : IM n, Reg Y 0 ∧ ∀ i j, T i j = X i j + (b:ℤ)*Y i j := by
  have h (i j) : ∃ y : ℤ, T i j - X i j = (b:ℤ)*y := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub,sub_eq_zero]
    exact congrFun (congrFun he i) j
  choose Y hY using h
  refine ⟨Y,?_,fun i j => by have := hY i j;omega⟩
  intro l
  have E := sum_congr (s₁ := univ) rfl (fun j _ => hY (ix l j) (jx l j))
  have t := ht l; have u := hx l; unfold line at t u
  rw [sum_sub_distrib,← mul_sum, t,u,sub_self] at E
  exact (mul_eq_zero.mp E.symm).resolve_left (by exact_mod_cast NeZero.ne b)

lemma splitDigit [NeZero b] {c : ℕ} (X : IM n) (hx : Reg X 0)
    (hb : ∀ i j, |X i j| ≤ (b:ℤ)*c) :
    ∃ Y Z : IM n, Reg Y 0 ∧ Reg Z 0 ∧ (∀ i j, X i j = Z i j + (b:ℤ)*Y i j) ∧
    (∀ i j, |Y i j| ≤ (c:ℤ)) ∧ (∀ i j, |Z i j| ≤ (b:ℤ)) ∧
    (∀ i j, X i j = 0 → Y i j = 0 ∧ Z i j = 0) := by
  obtain ⟨Z,hz,he,hbZ,hz0⟩ := smallLift (reduce b X) (regReduce X hx)
  obtain ⟨Y,hy,e1⟩ := extract X Z hx hz he.symm
  have bp : (0:ℤ) < b := by exact_mod_cast NeZero.pos b
  refine ⟨Y,Z,hy,hz,e1,?_,fun i j => (hbZ i j).le,?_⟩
  · intro i j
    have L := abs_le.mp (hb i j)
    have H := abs_lt.mp (hbZ i j)
    have E := e1 i j
    apply abs_le.mpr
    constructor
    · by_contra! bad
      have := mul_le_mul_of_nonneg_left (show Y i j ≤ -(c:ℤ)-1 by omega) bp.le
      linarith
    · by_contra! bad
      have := mul_le_mul_of_nonneg_left (show (c:ℤ)+1 ≤ Y i j by omega) bp.le
      linarith
  · intro i j h0
    have z := hz0 i j (by simp [reduce,h0])
    have e := e1 i j
    rw [h0,z,zero_add] at e
    exact ⟨(mul_eq_zero.mp e.symm).resolve_left bp.ne',z⟩


lemma signed (X : IM n) (hx : Reg X 0) (hn : normCap X D) (m : ℕ) :
    Representable (reduce m X) (D/2 + D/2) := by
  let P := fun i j => (X i j).toNat
  let Q := fun i j => (-(X i j)).toNat
  have eq (i j) : (P i j : ℤ) - Q i j = X i j := by unfold P Q; omega
  have absE (i j) : (P i j : ℤ) + Q i j = |X i j| := by
    unfold P Q;rw [abs_eq_max_neg];omega
  have sums (l : Ln n) : line l P = line l Q ∧ line l P ≤ D/2 := by
    have E := sum_congr (s₁ := univ) rfl (fun j _ => eq (ix l j) (jx l j))
    have F := sum_congr (s₁ := univ) rfl (fun j _ => absE (ix l j) (jx l j))
    have H := hn l
    have K := hx l
    unfold line at K H ⊢
    rw [sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,K] at E
    rw [sum_add_distrib,← Nat.cast_sum,← Nat.cast_sum] at F
    dsimp only at H
    omega
  obtain ⟨Z,hZ⟩ := finish P (D := D/2) (fun l => (sums l).2)
  have qz : Reg (fun i j => Q i j + Z i j) (D/2) := by
    intro l
    have H := hZ l
    have L := (sums l).1
    unfold line at H L ⊢
    rw [sum_add_distrib] at H
    rw [sum_add_distrib,← L,H]
  have rep := rep_add (rep_regular (1:ZMod m) (fun i j => P i j + Z i j)
      (fun i => hZ (.inl i)) (fun j => hZ (.inr j)))
    (rep_regular (-1:ZMod m) (fun i j => Q i j + Z i j)
      (fun i => qz (.inl i)) (fun j => qz (.inr j)))
  convert rep using 1
  funext i j
  have h := congrArg (fun x : ℤ => (x:ZMod m)) (eq i j)
  simp only [Int.cast_sub, Int.cast_natCast] at h
  simp only [reduce,← h,Nat.cast_add]; ring

lemma margin_fix (T : IM n) (h : ∀ l, |line l T| ≤ (e:ℤ)) :
    ∃ F : IM n, Reg (fun i j => T i j + F i j) 0 ∧ normCap F (3*e) := by
  let a := fun l => ((e:ℤ) - line l T).toNat
  have aeq (l) : (a l : ℤ) = (e:ℤ) - line l T :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (abs_le.mp (h l)).2)
  have tot : ∑ i, a (.inl i) = ∑ j, a (.inr j) := by
    apply Nat.cast_injective (R := ℤ)
    simp only [Nat.cast_sum,aeq,sum_sub_distrib,line,ix,jx,Sum.elim_inl,Sum.elim_inr,id_eq]
    rw [sum_comm (f := T)]
  obtain ⟨P,pr,pc⟩ := transport _ _ tot
  obtain ⟨Q,qr,qc⟩ := transport (fun _ : Fin n => e) (fun _ : Fin n => e) rfl
  let F : IM n := fun i j => (P i j : ℤ) - Q i j
  have HP (l) : line l P = a l := by cases l with | inl i => exact pr i | inr j => exact pc j
  have HQ : Reg Q e := by intro l; cases l with | inl i => exact qr i | inr j => exact qc j
  refine ⟨F,?_,?_⟩
  · intro l
    have p := HP l;have q := HQ l
    unfold line at p q ⊢
    simp only [F,sum_add_distrib,sum_sub_distrib,← Nat.cast_sum,p,q,aeq,line]
    ring
  · intro l
    have p := HP l;have q := HQ l
    have h1 := (abs_le.mp (h l)).1
    have u := aeq l
    unfold line at p q ⊢
    have H (i j) : |F i j| ≤ (P i j : ℤ) + Q i j := by unfold F;rw [abs_le];omega
    apply le_trans (sum_le_sum (fun j _ => H (ix l j) (jx l j)))
    rw [sum_add_distrib,← Nat.cast_sum,← Nat.cast_sum,p,q]
    omega

end SemimagicAsymptotic

