import Carry

namespace SemimagicAsymptotic
open Finset
variable {n m b s D : ℕ}

lemma combine_int {r t : ℕ} (X Z Y : IM n)
    (eq : ∀ i j, X i j = Z i j + (b:ℤ)*Y i j)
    (hz : Representable (reduce m Z) r) (hy : Representable (reduce m Y) t) :
    Representable (reduce m X) (r+t) := by
  convert rep_add hz (rep_scale (b:ZMod m) hy) using 1
  funext i j
  simp only [reduce,eq,Int.cast_add,Int.cast_mul,Int.cast_natCast]

def fee (D s : ℕ) := 3*D+36*s+32*s*s

lemma digit_cost (hb : b = 2*s+1) (D : ℕ) :
    (b-1)*degree b D + ((D+3*(4*s))/2+(D+3*(4*s))/2) +
      ((s*(4*b)+b*(3*(4*s)))/2+(s*(4*b)+b*(3*(4*s)))/2) ≤ fee D s := by
  have L := degree_le b D
  have p : 4 ≤ degree b D := by exact Nat.le_add_left _ _
  have c : (b-1)*degree b D + degree b D = b*degree b D := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ b)]
  have u : (b-1)*degree b D + 4 ≤ 2*D+4*b := by omega
  have v : (s*(4*b)+b*(3*(4*s)))/2+(s*(4*b)+b*(3*(4*s)))/2 ≤
      s*(4*b)+b*(3*(4*s)) := by omega
  have w : (D+3*(4*s))/2+(D+3*(4*s))/2 ≤ D+3*(4*s) := by omega
  unfold fee
  subst b
  linarith only [u,v,w]

lemma digit [NeZero b] (hb : b = 2*s+1) (m : ℕ) (T : IM n) (ht : Reg T 0)
    (size : ∀ i j, |T i j| ≤ (b:ℤ)) (W : Mat n ℕ) (hw : Reg W D)
    (supp : ∀ i j, W i j = 0 → T i j = 0) :
    ∃ r, Representable (reduce m T) r ∧ r ≤ fee D s := by
  obtain ⟨V,Z,hU,mass,res,hZ⟩ := pieces W hw (reduce b T)
    (fun i j z => by simp [reduce,supp i j z])
  let U := fun a i j => V a i j + Z a i j
  let P := weigh s V
  let E := weigh s Z
  have iden : weigh s U = fun i j => P i j + E i j := by
    funext i j
    simp only [P,E,U,weigh,Nat.cast_add,mul_add,sum_add_distrib]
  have hp (i j) : |P i j| ≤ (s:ℤ)*(2*W i j) := by
    simpa only [mass,Nat.cast_mul,Nat.cast_ofNat] using weigh_bound hb V i j
  have he : reduce b P = reduce b T := by
    funext i j
    change ((P i j):ZMod b) = _
    simp only [P,weigh,Int.cast_sum,Int.cast_mul,Int.cast_natCast,center_cast,res]
  obtain ⟨Y,hy,eq⟩ := carry hb T P W hw size supp hp he
  have reg := weigh_reg hb U hU
  have rep := weigh_rep s m U hU
  rw [iden] at reg rep
  obtain ⟨F,R,hf,hr,nf,nr,id2⟩ := fix_carry T P E Y ht reg (weigh_cap hb Z hZ) hy eq
  have hrep := rep_add (rep_add rep (rep_scale (b:ZMod m) (signed F hf nf m))) (signed R hr nr m)
  refine ⟨_,?_,digit_cost hb D⟩
  convert hrep using 1
  funext i j
  simp only [reduce,id2,Int.cast_add,Int.cast_mul,Int.cast_natCast]

lemma sparse (m : ℕ) (X : IM n) (hx : Reg X 0)
    (size : ∀ i j, |X i j| < (m:ℤ)) (W : Mat n ℕ) (hw : Reg W D)
    (supp : ∀ i j, W i j = 0 → X i j = 0) :
    ∃ r, Representable (reduce m X) r ∧ r ≤ (m-1)*D := by
  have H (i j) : |X i j| ≤ ((m-1:ℕ):ℤ)*(W i j:ℤ) := by
    by_cases h : W i j = 0
    · simp [supp i j h,h]
    have t := size i j
    exact le_trans (show |X i j| ≤ ((m-1:ℕ):ℤ) by omega)
      (le_mul_of_one_le_right (by positivity) (by omega))
  have hn : normCap X ((m-1)*D) := by
    intro l
    apply le_trans (sum_le_sum (fun j _ => H (ix l j) (jx l j)))
    have k := hw l; unfold line at k
    rw [← mul_sum,← Nat.cast_sum,k,Nat.cast_mul]
  exact ⟨_,signed X hx hn m,by omega⟩

end SemimagicAsymptotic
