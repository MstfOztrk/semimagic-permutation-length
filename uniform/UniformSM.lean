import Radix

namespace SemimagicAsymptotic
open Finset
variable {n m : ℕ}

def diagonal {R : Type} [Zero R] (n : ℕ) (d : R) : Mat n R :=
  fun i j => if i = j then d else 0

lemma reg_diag {R : Type} [AddCommMonoid R] (n : ℕ) (d : R) :
    Reg (diagonal n d) d := by
  intro l
  cases l <;> simp [diagonal,line,ix,jx]

lemma rep_diag (n : ℕ) (d : ZMod m) : Representable (diagonal n d) 1 := by
  refine ⟨fun _ => Equiv.refl _,fun _ => d,?_⟩
  intro i j
  simp [diagonal,mul_ite]

lemma primary [NeZero m] (A : Square m n) (ha : SemiMagic A) :
    ∃ (S H : Square m n) (W : Mat n ℕ),
    Representable S ((m-1)*degree m n + 1) ∧ Reg H 0 ∧
    Reg W (4*m+1) ∧ (∀ i j, W i j = 0 → H i j = 0) ∧ ∀ i j, A i j = S i j + H i j := by
  have hr : Reg (fun _ _ : Fin n => (1:ℕ)) n := by intro l;simp [line]
  obtain ⟨V,Z,hU,_,res,hZ⟩ := pieces _ hr A (fun i j z => by contradiction)
  let U := fun a i j => V a i j + Z a i j
  let P : Square m n := fun i j => ∑ a, a*(U a i j:ZMod m)
  have rep : Representable P ((m-1)*degree m n) := assemble U hU id rfl
  obtain ⟨d,r,c⟩ := semimagic_sub ha (rep_semimagic rep)
  let H := fun i j => A i j - P i j - diagonal n d i j
  let L := fun i j => (∑ a, Z a i j) + diagonal n (1:ℕ) i j
  have cap : Cap L (4*m+1) := by
    intro l
    unfold line L
    rw [sum_add_distrib]
    exact add_le_add (hZ l) (reg_diag n (1:ℕ) l).le
  obtain ⟨K,hk⟩ := finish L cap
  refine ⟨_,H,_,rep_add rep (rep_diag n d),?_,hk,?_,?_⟩
  · intro l
    have g : line l (fun i j => A i j - P i j) = d := by
      cases l with | inl i => exact r i | inr j => exact c j
    have f := reg_diag n d l
    unfold line at g f ⊢
    unfold H
    rw [sum_sub_distrib,g,f,sub_self]
  · intro i j z
    have hz : L i j = 0 := Nat.eq_zero_of_add_eq_zero_right z
    unfold L at hz
    have nd : i ≠ j := by
      intro he
      simp [diagonal,he] at hz
    have z0 (a) : Z a i j = 0 := by
      have u : Z a i j ≤ ∑ x, Z x i j :=
        single_le_sum (f := fun x => Z x i j) (fun _ _ => Nat.zero_le _) (mem_univ a)
      omega
    simp only [H,P,U,z0,add_zero,res,diagonal,if_neg nd,sub_self]
  · intro i j
    unfold H;ring

/-- Every semi-magic square admits an explicit length bound uniform in both parameters. -/
theorem uniform_rep (hm : 2 ≤ m) (A : Square m n) (ha : SemiMagic A) :
    ∃ r, Representable A r ∧ m*r ≤ 2*(m-1)*n + 52*m*m := by
  haveI : NeZero m := ⟨by omega⟩
  obtain ⟨S,H,W,hs,hh,hw,supp,eq⟩ := primary A ha
  obtain ⟨r,rep,cost⟩ := correction hm H hh W hw supp
  have iden : A = fun i j => S i j + H i j := funext fun i => funext (eq i)
  rw [iden]
  refine ⟨_,rep_add hs rep,?_⟩
  have h1 := Nat.mul_le_mul_left (m-1) (degree_le m n)
  have h2 := Nat.mul_le_mul_left m cost
  linarith only [h1,h2]

theorem uniform_bound (m n : ℕ) (hm : 2 ≤ m) :
    UniformBound m n ((2*(m-1)*n + 52*m*m)/m) := by
  intro A ha
  obtain ⟨r,rep,hr⟩ := uniform_rep hm A ha
  exact ⟨r,(Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm];exact hr),rep⟩

/-- Multiplying through by m avoids truncated natural-number division. -/
theorem uniform_B (m n : ℕ) (hm : 2 ≤ m) :
    m*B m n ≤ 2*(m-1)*n + 52*m*m := by
  have h : B m n ≤ (2*(m-1)*n + 52*m*m)/m := Nat.sInf_le (uniform_bound m n hm)
  rw [Nat.mul_comm m (B m n)]
  exact (Nat.le_div_iff_mul_le (by omega : 0 < m)).1 h

#print axioms uniform_rep
#print axioms uniform_bound
#print axioms uniform_B
end SemimagicAsymptotic
