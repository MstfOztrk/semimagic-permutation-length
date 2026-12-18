import Weights
namespace SemimagicAsymptotic
open Finset
variable {n m b s D e : ℕ}

lemma norm_plus {X Y : IM n} (hx : normCap X D) (hy : normCap Y e) :
    normCap (fun i j => X i j + Y i j) (D+e) := by
  intro l
  apply le_trans (sum_le_sum (fun j _ => abs_add_le (X (ix l j) (jx l j)) (Y (ix l j) (jx l j))))
  rw [sum_add_distrib,Nat.cast_add]
  exact add_le_add (hx l) (hy l)

lemma norm_times {X : IM n} (hx : normCap X D) (b : ℕ) :
    normCap (fun i j => (b:ℤ)*X i j) (b*D) := by
  intro l
  simp only [line,abs_mul,abs_of_nonneg (Nat.cast_nonneg b : (0:ℤ) ≤ b),← mul_sum,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (hx l) (by positivity)

lemma zero_diff (T S F : IM n) (ht : Reg T 0) (hs : Reg S 0) (hf : Reg F 0) (b : ℕ) :
    Reg (fun i j => T i j - S i j - (b:ℤ)*F i j) 0 := by
  intro l
  have t := ht l;have u := hs l;have v := hf l
  unfold line at t u v ⊢
  simp only [sum_sub_distrib,← mul_sum,t,u,v,mul_zero,sub_self]

lemma carry [NeZero b] (hb : b = 2*s+1)
    (T P : IM n) (W : Mat n ℕ) (hw : Reg W D)
    (ht : ∀ i j, |T i j| ≤ (b:ℤ)) (supp : ∀ i j, W i j = 0 → T i j = 0)
    (hp : ∀ i j, |P i j| ≤ (s:ℤ)*(2*W i j))
    (he : reduce b P = reduce b T) :
    ∃ Y : IM n, normCap Y D ∧ ∀ i j, T i j = P i j + (b:ℤ)*Y i j := by
  have h (i j) : ∃ y : ℤ, T i j - P i j = (b:ℤ)*y := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub,sub_eq_zero]
    exact congrFun (congrFun he.symm i) j
  choose Y hY using h
  have bp : (0:ℤ) < b := by exact_mod_cast NeZero.pos b
  have hb' : (b:ℤ) = 2*s+1 := by exact_mod_cast hb
  have H (i j) : |Y i j| ≤ (W i j:ℤ) := by
    have eq := hY i j
    have p := hp i j
    by_cases z : W i j = 0
    · simp only [z,Nat.cast_zero,mul_zero,abs_nonpos_iff] at p
      rw [supp i j z,p,sub_self] at eq
      rw [(mul_eq_zero.mp eq.symm).resolve_left bp.ne',abs_zero]; positivity
    have L : (b:ℤ)*|Y i j| ≤ b + (s:ℤ)*(2*W i j) := by
      rw [← abs_of_pos bp,← abs_mul,← eq,abs_of_pos bp]
      exact (abs_sub _ _).trans (add_le_add (ht i j) p)
    by_contra! bad
    have U := mul_le_mul_of_nonneg_left (show (W i j:ℤ)+1 ≤ |Y i j| by omega) bp.le
    have wp : (0:ℤ) < W i j := by omega
    rw [hb'] at L U
    linarith
  refine ⟨Y,?_,fun i j => by have := hY i j;omega⟩
  intro l
  apply le_trans (sum_le_sum (fun j _ => H (ix l j) (jx l j)))
  rw [← Nat.cast_sum]
  exact le_of_eq (congrArg (fun z : ℕ => (z:ℤ)) (hw l))

lemma fix_carry [NeZero b] (T P E Y : IM n)
    (ht : Reg T 0) (hs : Reg (fun i j => P i j + E i j) 0)
    (he : normCap E (s*(4*b))) (hy : normCap Y D)
    (eq : ∀ i j, T i j = P i j + (b:ℤ)*Y i j) :
    ∃ F R : IM n, Reg F 0 ∧ Reg R 0 ∧ normCap F (D+3*(4*s)) ∧
      normCap R (s*(4*b)+b*(3*(4*s))) ∧
      ∀ i j, T i j = P i j + E i j + (b:ℤ)*F i j + R i j := by
  have bound (l : Ln n) : |line l Y| ≤ ((4*s:ℕ):ℤ) := by
    have t := ht l;have u := hs l
    have k := sum_congr (s₁ := univ) rfl (fun j _ => eq (ix l j) (jx l j))
    have z : |line l E| ≤ ((s*(4*b):ℕ):ℤ) :=
      (abs_sum_le_sum_abs _ _).trans (he l)
    have iden : line l E = (b:ℤ)*line l Y := by
      unfold line at t u ⊢
      rw [sum_add_distrib] at u
      rw [sum_add_distrib,← mul_sum,t] at k
      omega
    have bp : (0:ℤ) < b := by exact_mod_cast NeZero.pos b
    rw [iden,abs_mul,abs_of_pos bp] at z
    push_cast at z ⊢
    by_contra! bad
    have := mul_lt_mul_of_pos_left bad bp
    linarith
  obtain ⟨G,hg,ng⟩ := margin_fix Y bound
  let F := fun i j => Y i j + G i j
  let R := fun i j => T i j - (P i j + E i j) - (b:ℤ)*F i j
  refine ⟨F,R,hg,zero_diff _ _ _ ht hs hg b,norm_plus hy ng,?_,?_⟩
  · intro l
    have K := norm_plus he (norm_times ng b) l
    have r (i j) : |R i j| = |E i j + (b:ℤ)*G i j| := by
      unfold R F
      rw [eq i j,← abs_neg (E i j + (b:ℤ)*G i j)]
      congr 1;ring
    simpa only [line,r] using K
  · intro i j;unfold R; ring
end SemimagicAsymptotic
