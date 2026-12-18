import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
namespace Rounding
open Finset
variable {I J E C : Type} [Fintype I] [Fintype J] [Fintype E] [Fintype C]
theorem nullvec (w : J → I → ℚ) (h : Fintype.card J < Fintype.card I) :
    ∃ z : I → ℚ, (∃ i, 0 < z i) ∧ ∀ j, ∑ i, w j i * z i = 0 := by
  classical
  let f : (I → ℚ) →ₗ[ℚ] (J → ℚ) := {
    toFun := fun x j => ∑ i, w j i * x i
    map_add' := by intros; ext; simp [mul_add,sum_add_distrib]
    map_smul' := by intros; ext; simp [mul_sum,mul_left_comm] }
  have n : ¬ Function.Injective f := by
    intro hin
    have le := LinearMap.finrank_le_finrank_of_injective hin
    rw [Module.finrank_pi, Module.finrank_pi] at le
    omega
  unfold Function.Injective at n
  push_neg at n
  obtain ⟨x,y,hxy,ne⟩ := n
  obtain ⟨i,ni⟩ : ∃ i, x i ≠ y i := by
    by_contra! K
    exact ne (funext K)
  rcases lt_or_gt_of_ne ni with l|l
  · refine ⟨y-x, ⟨i,sub_pos.mpr l⟩, ?_⟩
    exact fun j => congrFun (show f (y-x) = 0 by rw [map_sub,hxy,sub_self]) j
  · refine ⟨x-y, ⟨i,sub_pos.mpr l⟩, ?_⟩
    exact fun j => congrFun (show f (x-y) = 0 by rw [map_sub,hxy,sub_self]) j

def supp (x : I → ℚ) := univ.filter (fun i => 0 < x i)
theorem shrink (w : J → I → ℚ) (x : I → ℚ) (hx : ∀ i, 0 ≤ x i)
    (h : Fintype.card J < (supp x).card) :
    ∃ y : I → ℚ, (∀ i, 0 ≤ y i) ∧ supp y ⊂ supp x ∧
      ∀ j, ∑ i, w j i * y i = ∑ i, w j i * x i := by
  classical
  obtain ⟨z,⟨i,hi⟩,hz⟩ := nullvec (fun j (t : ↥(supp x)) => w j t.val)
    (by simpa using h)
  let d (u : I) := if ht : u ∈ supp x then z ⟨u,ht⟩ else 0
  have dp (u) (hu : 0 < d u) : 0 < x u := by
    unfold d at hu
    split at hu
    · rename_i he; exact (mem_filter.mp he).2
    · exact False.elim (lt_irrefl _ hu)
  have dz (j) : ∑ u, w j u * d u = 0 := by
    rw [← sum_subset (subset_univ (supp x)) (by intro u _ h; simp [d,h])]
    have e : (∑ u ∈ supp x, w j u * d u) =
        ∑ u : ↥(supp x), w j u.val * d u.val :=
      sum_subtype (supp x) (fun _ => Iff.rfl) (fun u => w j u * d u)
    rw [e]; simpa [d] using hz j
  have ho : (supp d).Nonempty := ⟨i.val, mem_filter.mpr ⟨mem_univ _,by simpa [d] using hi⟩⟩
  obtain ⟨a,ha,hmin⟩ := exists_min_image _ (fun u => x u / d u) ho
  have pa := (mem_filter.mp ha).2
  let t := x a / d a
  have tp : 0 < t := div_pos (dp a pa) pa
  let y := fun u => x u - t * d u
  have yn (u) : 0 ≤ y u := by
    apply sub_nonneg.mpr
    by_cases hu : 0 < d u
    · exact (le_div_iff₀ hu).mp (hmin u (mem_filter.mpr ⟨mem_univ _,hu⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos tp.le (le_of_not_gt hu)).trans (hx u)
  refine ⟨y,yn,⟨?_,?_⟩,?_⟩
  · intro u hu
    by_contra hn
    have H := (mem_filter.mp hu).2
    simp [y,d,hn] at H
    exact hn (mem_filter.mpr ⟨mem_univ _,H⟩)
  · intro H
    have K := (mem_filter.mp (H (show a ∈ supp x from mem_filter.mpr ⟨mem_univ _,dp a pa⟩))).2
    simp [y,t,div_mul_cancel₀ _ pa.ne'] at K
  · intro j
    simp only [y,mul_sub,sum_sub_distrib, mul_left_comm (w j _) t, ← mul_sum, dz, mul_zero, sub_zero]


def tight (w : C → I → ℚ) (R : C → ℚ) (x : I → ℚ) :=
  univ.filter fun c => R c + 4 < ∑ i ∈ supp x, w c i
def Good (w : C → I → ℚ) (R : C → ℚ) (x : I → ℚ) :=
  ∀ c ∈ tight w R x, ∑ i, w c i * x i ≤ R c

theorem room (w : C → I → ℚ) (R : C → ℚ) (x : I → ℚ)
    (wp : ∀ c i, 0 ≤ w c i) (ws : ∀ i, ∑ c, w c i ≤ 4)
    (xp : ∀ i, 0 ≤ x i) (xu : ∀ i, x i ≤ 1)
    (g : Good w R x) (h : ∑ i, x i < ((supp x).card : ℚ)) :
    ((tight w R x).card : ℚ) + ∑ i, x i < ((supp x).card : ℚ) := by
  classical
  let S := supp x
  let T := tight w R x
  have outside (i) (hi : i ∉ S) : x i = 0 := by
    have h0 : ¬ 0 < x i := fun a => hi (mem_filter.mpr ⟨mem_univ _,a⟩)
    exact le_antisymm (le_of_not_gt h0) (xp i)
  have total : ∑ i ∈ S, x i = ∑ i, x i :=
    sum_subset (subset_univ S) (fun i _ a => outside i a)
  have margin (c) (hc : c ∈ T) : 4 < ∑ i ∈ S, w c i * (1 - x i) := by
    have l : R c + 4 < ∑ i ∈ S, w c i := (mem_filter.mp hc).2
    have u : ∑ i ∈ S, w c i * x i ≤ R c := by
      rw [sum_subset (subset_univ S) (by intro i _ hi; rw [outside i hi,mul_zero])]
      exact g c hc
    simp only [mul_sub,mul_one,sum_sub_distrib]
    linarith
  by_cases e : T.Nonempty
  · have low := sum_lt_sum (fun c hc => (margin c hc).le)
      (show ∃ c ∈ T, 4 < ∑ i ∈ S, w c i * (1-x i) from
        e.imp (by intro c hc; exact ⟨hc,margin c hc⟩))
    rw [sum_comm (s := T) (t := S)] at low
    have upper := sum_le_sum (s := S) (fun i _ => show
        ∑ c ∈ T, w c i * (1 - x i) ≤ 4 * (1 - x i) from by
      rw [← sum_mul]
      have u := (sum_le_sum_of_subset_of_nonneg (f := fun c => w c i)
        (subset_univ T) (fun c _ _ => wp c i)).trans (ws i)
      exact mul_le_mul_of_nonneg_right u (sub_nonneg.mpr (xu i)))
    have L := low.trans_le upper
    rw [← mul_sum,sum_sub_distrib,total,sum_const,sum_const] at L
    simp only [nsmul_eq_mul,mul_one] at L
    change (T.card : ℚ) + ∑ i, x i < (S.card : ℚ)
    linarith
  · change (T.card : ℚ) + ∑ i, x i < _
    simpa [not_nonempty_iff_eq_empty.mp e] using h

variable {A : Type} [Fintype A]
theorem rounded (w : C → E × A → ℚ) (R : C → ℚ)
    (wp : ∀ c i, 0 ≤ w c i) (ws : ∀ i, ∑ c, w c i ≤ 4)
    (x : E × A → ℚ) (xp : ∀ i, 0 ≤ x i)
    (xe : ∀ e, ∑ a, x (e,a) = 1) (g : Good w R x) :
    ∃ f : E → A, ∀ c, ∑ e, w c (e, f e) ≤ R c + 4 := by
  classical
  suffices H : ∀ k, ∀ y : E × A → ℚ, (supp y).card ≤ k → (∀ i, 0 ≤ y i) →
      (∀ e, ∑ a, y (e,a) = 1) → Good w R y →
      ∃ f : E → A, ∀ c, ∑ e, w c (e, f e) ≤ R c + 4 from
    H _ x le_rfl xp xe g
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro y hy yp ye gy
    have yu (i) : y i ≤ 1 := by
      obtain ⟨e,a⟩ := i
      rw [← ye e]
      exact single_le_sum (f := fun u => y (e,u)) (fun _ _ => yp _) (mem_univ a)
    have total : ∑ i, y i = (Fintype.card E : ℚ) := by
      rw [Fintype.sum_prod_type]; simp [ye]
    by_cases small : (supp y).card ≤ Fintype.card E
    · have pos (e : E) : ∃ a : A, 0 < y (e,a) := by
        by_contra! no
        have le := sum_nonpos (s := univ) (fun a _ => no a)
        rw [ye] at le; exact not_le.mpr zero_lt_one le
      choose f hf using pos
      let F := fun e => (e,f e)
      have inj : Function.Injective F := fun _ _ h => congrArg Prod.fst h
      have eq : univ.image F = supp y := by
        apply eq_of_subset_of_card_le
        · intro i hi
          obtain ⟨e,_,rfl⟩ := mem_image.mp hi
          exact mem_filter.mpr ⟨mem_univ _,hf e⟩
        · rw [card_image_of_injective _ inj,card_univ]; exact small
      have Y (e) : y (e,f e) = 1 := by
        rw [← ye e]
        symm
        apply sum_eq_single_of_mem _ (mem_univ _)
        intro a _ ne
        apply le_antisymm _ (yp _)
        by_contra! bad
        have he : (e,a) ∈ supp y := mem_filter.mpr ⟨mem_univ _,bad⟩
        rw [← eq] at he
        obtain ⟨v,_,hv⟩ := mem_image.mp he
        simp [F] at hv
        exact ne (hv.1 ▸ hv.2.symm)
      refine ⟨f,fun c => ?_⟩
      by_cases tc : c ∈ tight w R y
      · have l := sum_le_sum_of_subset_of_nonneg (f := fun i => w c i * y i)
          (subset_univ (univ.image F)) (fun i _ _ => mul_nonneg (wp c i) (yp i))
        rw [sum_image inj.injOn] at l
        simp only [F,Y,mul_one] at l
        exact (l.trans (gy c tc)).trans (by linarith)
      · have l : ∑ i ∈ supp y, w c i ≤ R c + 4 := le_of_not_gt
          (fun he => tc (mem_filter.mpr ⟨mem_univ _,he⟩))
        rw [← eq,sum_image inj.injOn] at l; exact l
    let T := tight w R y
    let M : (↥T ⊕ E) → E × A → ℚ := Sum.elim (fun c => w c.val)
      (fun e i => if i.1 = e then 1 else 0)
    have ht : ∑ i, y i < ((supp y).card : ℚ) := by rw [total]; exact_mod_cast (not_le.mp small)
    have hdim := room w R y wp ws yp yu gy ht
    rw [total] at hdim
    obtain ⟨z,zp,zs,ze⟩ := shrink M y yp (by
      rw [Fintype.card_sum,Fintype.card_coe]
      exact_mod_cast hdim)
    apply ih (supp z).card ((card_lt_card zs).trans_le hy) z le_rfl zp
    · intro e
      have H := ze (.inr e)
      simp [M,Fintype.sum_prod_type,ite_mul,← sum_ite_irrel] at H
      rw [sum_comm, sum_comm (s := (univ : Finset E)) (f := fun x a => if x = e then y (x,a) else 0)] at H
      simp only [sum_ite_eq',mem_univ,ite_true] at H
      exact H.trans (ye e)
    · intro c hc
      have U := (mem_filter.mp hc).2
      have L := sum_le_sum_of_subset_of_nonneg (f := w c) zs.1 (fun i _ _ => wp c i)
      have ct : c ∈ T := mem_filter.mpr ⟨mem_univ _,U.trans_le L⟩
      exact (ze (.inl ⟨c,ct⟩)).trans_le (gy c ct)


theorem uniform [Nonempty A] (w : C → E → A → ℕ) (d : ℕ)
    (ws : ∀ e a, ∑ c, w c e a ≤ 4)
    (tot : ∀ c, ∑ e, ∑ a, w c e a ≤ d) :
    ∃ f : E → A, ∀ c, ∑ e, w c e (f e) ≤ d / Fintype.card A + 4 := by
  let m := Fintype.card A
  have hm : 0 < m := Fintype.card_pos
  have mp : (0 : ℚ) < m := by exact_mod_cast hm
  let W := fun (c : C) (i : E × A) => (w c i.1 i.2 : ℚ)
  have ws' (i) : ∑ c, W c i ≤ 4 := by unfold W;exact_mod_cast ws i.1 i.2
  let x := fun _ : E × A => (m : ℚ)⁻¹
  have unit (e) : ∑ a, x (e,a) = 1 := by simp [x, m,hm.ne']
  have good : Good W (fun _ => (d : ℚ)/m) x := by
    intro c _
    unfold W x
    rw [← sum_mul,← div_eq_mul_inv,Fintype.sum_prod_type]
    apply div_le_div_of_nonneg_right _ mp.le
    exact_mod_cast tot c
  obtain ⟨f,hf⟩ := rounded W _ (fun _ _ => Nat.cast_nonneg _) ws' x
    (fun _ => (inv_pos.mpr mp).le) unit good
  refine ⟨f, fun c => ?_⟩
  have h := hf c
  change ∑ e, (w c e (f e) : ℚ) ≤ (d : ℚ)/m+4 at h
  have H : (∑ e, w c e (f e))*m ≤ d + 4*m := by
    have hh := (le_div_iff₀ mp).mp (show (∑ e, (w c e (f e) : ℚ))-4 ≤ d/(m:ℚ) by linarith)
    rw [sub_mul] at hh
    exact_mod_cast (sub_le_iff_le_add.mp hh)
  have H' : (∑ e, w c e (f e)) - 4 ≤ d/m := by
    apply (Nat.le_div_iff_mul_le hm).mpr
    rw [Nat.sub_mul];omega
  change _ ≤ d/m + 4
  omega
end Rounding
