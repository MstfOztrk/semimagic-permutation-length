import CoreSM
import Round
namespace SemimagicAsymptotic
open Finset
abbrev Mat (n : ℕ) (R : Type) := Fin n → Fin n → R
abbrev Ln (n : ℕ) := Fin n ⊕ Fin n
variable {n D m b : ℕ}
def ix (l : Ln n) (j : Fin n) := Sum.elim id (fun _ => j) l
def jx (l : Ln n) (j : Fin n) := Sum.elim (fun _ => j) id l
abbrev line {R : Type} [AddCommMonoid R] (l : Ln n) (X : Mat n R) :=
  ∑ j, X (ix l j) (jx l j)
def Reg {R : Type} [AddCommMonoid R] (X : Mat n R) (d : R) :=
  ∀ l, line l X = d
def Cap {R : Type} [AddCommMonoid R] [LE R] (X : Mat n R) (d : R) :=
  ∀ l, line l X ≤ d

lemma finish (V : Mat n ℕ) (h : Cap V D) :
    ∃ Z : Mat n ℕ, Reg (fun i j => V i j + Z i j) D := by
  obtain ⟨Z,_,_,r,c⟩ := regular_completion V (fun i => h (.inl i)) (fun j => h (.inr j))
  exact ⟨Z,fun l => by cases l with | inl i => exact r i | inr j => exact c j⟩

def hit (x a u : ZMod b) : ℕ := (if u=a then 1 else 0) + (if x-u=a then 1 else 0)

variable [NeZero b]
lemma hitA (x u : ZMod b) : ∑ a, hit x a u = 2 := by
  simp only [hit,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
lemma hitU (x a : ZMod b) : ∑ u, hit x a u = 2 := by
  have E (u : ZMod b) : x-u = a ↔ u = x-a := by rw [sub_eq_iff_eq_add,eq_sub_iff_add_eq,add_comm a,eq_comm]
  simp only [hit,E,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
lemma hitZ (x u : ZMod b) : ∑ a, a * (hit x a u : ZMod b) = x := by
  simp only [hit,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_add,mul_ite,
    mul_one,mul_zero,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
  exact add_sub_cancel _ _

open scoped Classical
lemma twice (d D : ℕ) (hd : d ≤ D) : (∑ t : Fin D, if t.val < d then 2 else 0 : ℕ) = 2*d := by
  rw [Fin.sum_univ_eq_sum_range (fun t => if t < d then 2 else 0), ← sum_filter]
  have h : (range D).filter (fun t => t < d) = range d := by ext; simp;omega
  rw [h,sum_const,card_range,smul_eq_mul,mul_comm]

lemma select_sum {R : Type} [AddCommMonoid R] (W : Mat n ℕ)
    (l : Ln n) (v : Fin n → Fin n → Fin D → R) :
    (∑ p : Fin n × Fin n × Fin D,
      if (Sum.elim (fun i => p.1 = i) (fun j => p.2.1 = j) l ∧ p.2.2.val < W p.1 p.2.1)
      then v p.1 p.2.1 p.2.2 else 0) =
    line l (fun i j => ∑ t : Fin D, if t.val < W i j then v i j t else 0) := by
  cases l with
  | inl i =>
    simp only [Fintype.sum_prod_type,Sum.elim_inl,ite_and,← ite_sum_zero]
    rw [sum_ite_eq',if_pos (mem_univ _)]
    rfl
  | inr j =>
    simp only [Fintype.sum_prod_type,Sum.elim_inr,ite_and,← ite_sum_zero]
    simp only [sum_ite_eq',mem_univ,ite_true]
    rfl

lemma bounded_pairs (W : Mat n ℕ) (hw : Reg W D)
    (X : Fin n → Fin n → Fin D → ZMod b) :
    ∃ U : Fin n → Fin n → Fin D → ZMod b, ∀ a : ZMod b,
      Cap (fun i j => ∑ t : Fin D, if t.val < W i j then hit (X i j t) a (U i j t) else 0)
        (2*D/b+4) := by
  classical
  let w := fun (p : Ln n × ZMod b) (z : Fin n × Fin n × Fin D) (u : ZMod b) =>
    if (Sum.elim (fun i => z.1 = i) (fun j => z.2.1 = j) p.1 ∧ z.2.2.val < W z.1 z.2.1)
      then hit (X z.1 z.2.1 z.2.2) p.2 u else 0
  have ws (z u) : ∑ p, w p z u ≤ 4 := by
    rw [Fintype.sum_prod_type,Fintype.sum_sum_type]
    simp only [w,Sum.elim_inl,Sum.elim_inr,ite_and,← ite_sum_zero,hitA,sum_ite_eq,mem_univ,ite_true]
    split <;> decide
  have tot (p) : ∑ z, ∑ u, w p z u ≤ 2*D := by
    simp only [w,← ite_sum_zero,hitU]
    rw [select_sum W p.1 (fun _ _ _ => (2:ℕ))]
    have hW (i j) : W i j ≤ D := by
      have hi : ∑ k, W i k = D := hw (.inl i)
      exact (single_le_sum (f := W i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans_eq hi
    simp only [line,twice _ _ (hW _ _),← mul_sum]
    exact le_of_eq (congrArg (2 * ·) (hw p.1))
  obtain ⟨f,hf⟩ := Rounding.uniform w (2*D) ws tot
  refine ⟨fun i j k => f (i,j,k),fun a l => ?_⟩
  have H := hf (l,a)
  rw [ZMod.card] at H
  rw [← select_sum W l (fun i j t => hit (X i j t) a (f (i,j,t)))]
  exact H


def degree (b D : ℕ) := 2*D/b+4
lemma degree_le (b D : ℕ) : b * degree b D ≤ 2*D+4*b := by
  unfold degree;rw [mul_add,mul_comm b 4];exact Nat.add_le_add_right (Nat.mul_div_le _ _) _

lemma pieces (W : Mat n ℕ) (hw : Reg W D) (A : Square b n)
    (supp : ∀ i j, W i j = 0 → A i j = 0) :
    ∃ V Z : ZMod b → Mat n ℕ,
      (∀ a, Reg (fun i j => V a i j + Z a i j) (degree b D)) ∧
      (∀ i j, ∑ a, V a i j = 2 * W i j) ∧
      (∀ i j, ∑ a, a * (V a i j : ZMod b) = A i j) ∧
      Cap (fun i j => ∑ a, Z a i j) (4*b) := by
  let X := fun i j (t : Fin D) => if t.val = 0 then A i j else 0
  obtain ⟨U,hU⟩ := bounded_pairs W hw X
  let V := fun a i j => ∑ t : Fin D, if t.val < W i j then hit (X i j t) a (U i j t) else 0
  choose Z hZ using fun a => finish (V a) (hU a)
  have hW (i j) : W i j ≤ D := by
    have hi : ∑ k, W i k = D := hw (.inl i)
    exact (single_le_sum (f := W i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans_eq hi
  have mass (i j) : ∑ a, V a i j = 2*W i j := by
    unfold V
    rw [sum_comm]
    simp only [← ite_sum_zero,hitA]
    exact twice _ _ (hW i j)
  refine ⟨V,Z,hZ,mass,?_,?_⟩
  · intro i j
    unfold V
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
    simp only [← ite_sum_zero,hitZ]
    by_cases e : W i j = 0
    · simp [e,supp i j e]
    · have lt := hW i j
      let t : Fin D := ⟨0,by omega⟩
      rw [sum_eq_single_of_mem t (mem_univ _)]
      · simp [X,t,Nat.pos_of_ne_zero e]
      · intro u _ hu
        have H : u.val ≠ 0 := fun h => hu (Fin.ext h)
        simp [X,H]
  · intro l
    have E : (∑ a, line l (fun i j => V a i j + Z a i j)) = b * degree b D := by
      simp only [show ∀ a, line l (fun i j => V a i j + Z a i j) = degree b D from
        fun a => hZ a l,sum_const,card_univ,ZMod.card,smul_eq_mul]
    unfold line at E
    rw [sum_comm] at E
    simp only [sum_add_distrib,mass,← mul_sum] at E
    have L := hw l
    unfold line at L ⊢
    rw [L] at E
    have := degree_le b D
    exact Nat.le_of_add_le_add_left (E.trans_le this)

lemma assemble {p : ℕ} (U : ZMod b → Mat n ℕ) (h : ∀ a, Reg (U a) p)
    (f : ZMod b → ZMod m) (fz : f 0 = 0) :
    Representable (fun i j => ∑ a, f a * (U a i j : ZMod m)) ((b-1)*p) := by
  have L := rep_sum (univ.erase (0 : ZMod b)) (fun a i j => f a * (U a i j : ZMod m))
    (fun _ => p) (fun a _ => rep_regular (f a) (U a) (fun i => h a (.inl i)) (fun j => h a (.inr j)))
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,smul_eq_mul] at L
  have eq (i j) : ∑ a ∈ univ.erase (0 : ZMod b), f a * (U a i j : ZMod m) =
      ∑ a, f a * (U a i j : ZMod m) := by
    have K := sum_erase_add univ (fun a => f a * (U a i j : ZMod m)) (mem_univ (0 : ZMod b))
    simpa only [fz,zero_mul,add_zero] using K
  simp_rw [eq] at L
  exact L

end SemimagicAsymptotic

