import Signed

namespace SemimagicAsymptotic
open Finset
variable {n m b D s : ℕ} [NeZero b]

def center (s : ℕ) (a : ZMod b) : ℤ :=
  if a.val ≤ s then (a.val : ℤ) else (a.val:ℤ) - b

omit [NeZero b] in
lemma center_zero (s : ℕ) : center s (0:ZMod b) = 0 := by simp [center]

lemma center_cast (s : ℕ) (a : ZMod b) : (center s a : ZMod b) = a := by
  unfold center; split <;> simp [ZMod.natCast_zmod_val]

lemma center_bound (hb : b = 2*s+1) (a : ZMod b) : |center s a| ≤ (s:ℤ) := by
  have := ZMod.val_lt a
  rw [abs_le]; unfold center; split <;> omega

lemma center_odd (hb : b = 2*s+1) (a : ZMod b) : center s (-a) = -center s a := by
  by_cases h : a = 0
  · simp [h,center_zero]
  haveI : NeZero a := ⟨h⟩
  have := ZMod.val_lt a
  have hp := mt (ZMod.val_eq_zero a).mp h
  unfold center; rw [ZMod.val_neg_of_ne_zero];split_ifs <;> omega

lemma center_sum (hb : b = 2*s+1) : ∑ a : ZMod b, center s a = 0 := by
  have h : ∑ a : ZMod b, center s (-a) = ∑ a : ZMod b, center s a :=
    Equiv.sum_comp (Equiv.neg (ZMod b)) (center s)
  simp only [center_odd hb,sum_neg_distrib] at h
  omega

def weigh (s : ℕ) (U : ZMod b → Mat n ℕ) : IM n :=
  fun i j => ∑ a, center s a * (U a i j:ℤ)

lemma weigh_bound (hb : b = 2*s+1) (U : ZMod b → Mat n ℕ) (i j : Fin n) :
    |weigh s U i j| ≤ (s:ℤ)*↑(∑ a, U a i j) := by
  unfold weigh
  apply le_trans (abs_sum_le_sum_abs _ _)
  rw [Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro a _
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℤ) ≤ U a i j)]
  exact mul_le_mul_of_nonneg_right (center_bound hb a) (by positivity)

lemma weigh_cap (hb : b = 2*s+1) (U : ZMod b → Mat n ℕ)
    (h : Cap (fun i j => ∑ a, U a i j) D) : normCap (weigh s U) (s*D) := by
  intro l
  apply le_trans (sum_le_sum (fun j _ => weigh_bound hb U (ix l j) (jx l j)))
  rw [← mul_sum,← Nat.cast_sum,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (h l)) (by positivity)

lemma weigh_reg (hb : b = 2*s+1) (U : ZMod b → Mat n ℕ)
    (h : ∀ a, Reg (U a) D) : Reg (weigh s U) 0 := by
  intro l
  have H (a) := h a l
  unfold line at H ⊢
  unfold weigh
  rw [sum_comm]
  simp only [← mul_sum,← Nat.cast_sum,H,← sum_mul,center_sum hb,zero_mul]

lemma weigh_rep (s m : ℕ) (U : ZMod b → Mat n ℕ) (h : ∀ a, Reg (U a) D) :
    Representable (reduce m (weigh s U)) ((b-1)*D) := by
  convert assemble U h (fun a => (center s a : ZMod m)) (by simp [center_zero]) using 1
  funext i j
  simp only [reduce,weigh,Int.cast_sum,Int.cast_mul,Int.cast_natCast]

end SemimagicAsymptotic
