import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Mathlib.Combinatorics.Hall.Basic

/- The draft's linear bound is proved as `draft_verified`.
   `myerson_except_four` gives the original bound away from order four. -/
namespace SemimagicAudit
open scoped BigOperators

def SemiMagic {n : ℕ} (A : Fin n → Fin n → ZMod 3) : Prop :=
  ∃ d : ZMod 3, (∀ i, ∑ j, A i j = d) ∧ (∀ j, ∑ i, A i j = d)

/-- Zero coefficients allow padding to length r; n is positive in the conjecture. -/
def Representable {n : ℕ} (A : Fin n → Fin n → ZMod 3) (r : ℕ) : Prop :=
  ∃ (p : Fin r → Equiv.Perm (Fin n)) (c : Fin r → ZMod 3),
    ∀ i j, A i j = ∑ t, c t * (if p t i = j then 1 else 0)

def MyersonConjecture : Prop :=
  ∀ n : ℕ, 0 < n → ∀ A : Fin n → Fin n → ZMod 3,
    SemiMagic A → Representable A ((3*n+1)/2)

def draftBound (n : ℕ) : ℕ :=
  if n % 3 = 0 then 4*(n/3)+1
  else if n % 3 = 1 then 4*(n/3)+3 else 4*(n/3)+4

def DraftClaim : Prop :=
  ∀ n : ℕ, 0 < n → ∀ A : Fin n → Fin n → ZMod 3,
    SemiMagic A → Representable A (draftBound n)

theorem lift_congruence (h b a : ℤ) (hb : (b : ZMod 3) = -a) :
    ((3*h-b : ℤ) : ZMod 3) = a := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  push_cast
  rw [h3]
  simp [hb]

theorem positive_identity (h1 h2 h0 T : ℤ) (hT : T = h1+h2+h0) :
    h1+2*h2+3*h0 = 2*T-h1+h0 := by omega

theorem line_bound_zero (a b c h1 h2 h0 T : ℕ)
    (hT : 3*T = 2*a+b) (hs : T = h1+h2+h0)
    (hround : (2*a)/3 ≤ h1) (hz : h0 = 0) :
    h1+2*h2+3*h0 ≤ (2*(a+b+c)+2)/3 := by omega

theorem line_bound_one (a b c h1 h2 h0 T : ℕ)
    (hT : 3*T = 2*a+b+1) (hs : T = h1+h2+h0)
    (hround : (2*a)/3 ≤ h1) (hz : h0 ≤ 1)
    (havoid : c ≤ 1 → h0 = 0) :
    h1+2*h2+3*h0 ≤ (2*(a+b+c)+4)/3 := by
  by_cases hc : c ≤ 1
  · have := havoid hc; omega
  · omega

theorem zero_cost_bound (n : ℕ) : 2*((2*n+2)/3) ≤ draftBound n := by
  unfold draftBound
  split_ifs <;> omega

theorem one_cost_bound (n : ℕ) : 2*((2*n+4)/3)-1 ≤ draftBound n := by
  unfold draftBound
  split_ifs <;> omega

theorem bound_implies_myerson_for_large (n : ℕ) (hn : 5 ≤ n) :
    draftBound n ≤ (3*n+1)/2 := by
  unfold draftBound
  split_ifs <;> omega

theorem order_one (A : Fin 1 → Fin 1 → ZMod 3) : Representable A 1 := by
  refine ⟨fun _ => Equiv.refl _, fun _ => A 0 0, ?_⟩
  intro i j
  fin_cases i
  fin_cases j
  simp

theorem order_two (A : Fin 2 → Fin 2 → ZMod 3) (hA : SemiMagic A) :
    Representable A 2 := by
  obtain ⟨d, hr, hc⟩ := hA
  have r0 := hr 0
  have c0 := hc 0
  have c1 := hc 1
  simp only [Fin.sum_univ_two] at r0 c0 c1
  have h10 : A 1 0 = A 0 1 := by linear_combination c0 - r0
  have h11 : A 1 1 = A 0 0 := by linear_combination c1 - r0
  refine ⟨![Equiv.refl _, Equiv.swap 0 1], ![A 0 0, A 0 1], ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, h10, h11]

section Matching
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def permEntry (p : Equiv.Perm ι) (i j : ι) : ℕ := if p i = j then 1 else 0

theorem permEntry_row (p : Equiv.Perm ι) (i : ι) : ∑ j, permEntry p i j = 1 := by
  simp [permEntry]

theorem permEntry_col (p : Equiv.Perm ι) (j : ι) : ∑ i, permEntry p i j = 1 := by
  have he (i : ι) : p i = j ↔ i = p.symm j := p.eq_symm_apply.symm
  simp [permEntry, he]

omit [DecidableEq ι] in
theorem regular_supported_perm (W : ι → ι → ℕ) (r : ℕ) (hr : 0 < r)
    (hrow : ∀ i, ∑ j, W i j = r) (hcol : ∀ j, ∑ i, W i j = r) :
    ∃ p : Equiv.Perm ι, ∀ i, 0 < W i (p i) := by
  classical
  have hall : ∀ S : Finset ι, S.card ≤ ({j | ∃ i ∈ S, 0 < W i j} : Finset ι).card := by
    intro S
    let T : Finset ι := univ.filter fun j => ∃ i ∈ S, 0 < W i j
    change S.card ≤ T.card
    have restrict (i : ι) (hi : i ∈ S) : ∑ j ∈ T, W i j = r := by
      rw [← hrow i]
      exact sum_subset (filter_subset _ _) (fun j _ hj => by
        have hz : ¬ 0 < W i j := fun hp => hj (mem_filter.mpr ⟨mem_univ _, i, hi, hp⟩)
        omega)
    have hle : S.card * r ≤ T.card * r := by
      calc
        S.card * r = ∑ i ∈ S, ∑ j ∈ T, W i j := by
          rw [sum_congr rfl restrict]
          simp
        _ = ∑ j ∈ T, ∑ i ∈ S, W i j := sum_comm
        _ ≤ ∑ j ∈ T, ∑ i : ι, W i j :=
          sum_le_sum fun j _ => sum_le_sum_of_subset (subset_univ S)
        _ = T.card * r := by simp [hcol]
    exact Nat.le_of_mul_le_mul_right hle hr
  obtain ⟨f, hf, hW⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective
    (fun i j => 0 < W i j)).mp hall
  exact ⟨Equiv.ofBijective f ⟨hf, (Finite.injective_iff_surjective).mp hf⟩, hW⟩

theorem regular_decompose (W : ι → ι → ℕ) (r : ℕ)
    (hrow : ∀ i, ∑ j, W i j = r) (hcol : ∀ j, ∑ i, W i j = r) :
    ∃ p : Fin r → Equiv.Perm ι, ∀ i j, W i j = ∑ t, permEntry (p t) i j := by
  induction r generalizing W with
  | zero =>
    refine ⟨Fin.elim0, fun i j => ?_⟩
    have hj := single_le_sum (f := W i) (fun _ _ => Nat.zero_le _) (mem_univ j)
    rw [hrow i] at hj
    simp [Nat.eq_zero_of_le_zero hj]
  | succ r ih =>
    obtain ⟨q, hq⟩ := regular_supported_perm W (r+1) (by omega) hrow hcol
    let V i j := W i j - permEntry q i j
    have hsplit (i j : ι) : W i j = permEntry q i j + V i j := by
      dsimp [V, permEntry]
      split
      · rename_i h
        have := hq i
        rw [h] at this
        omega
      · omega
    have vr (i : ι) : ∑ j, V i j = r := by
      have h := hrow i
      simp_rw [hsplit i] at h
      rw [sum_add_distrib, permEntry_row] at h
      omega
    have vc (j : ι) : ∑ i, V i j = r := by
      have h := hcol j
      have he : ∑ i, W i j = ∑ i, (permEntry q i j + V i j) :=
        sum_congr rfl fun i _ => hsplit i j
      rw [he, sum_add_distrib, permEntry_col] at h
      omega
    obtain ⟨p, hp⟩ := ih V vr vc
    refine ⟨Fin.cons q p, fun i j => ?_⟩
    rw [Fin.sum_univ_succ, hsplit i j, hp i j]
    simp

def Forbidden {R : Type*} [Zero R] (A : ι → ι → R) (i j : ι) : Prop :=
  A i j = 0 ∧ ((∀ k, A i k = 0 → k = j) ∨ (∀ k, A k j = 0 → k = i))

omit [DecidableEq ι] in
theorem avoiding_perm {R : Type*} [Zero R] (A : ι → ι → R)
    (hrow : ∀ i, ∃ j, A i j ≠ 0) (hcol : ∀ j, ∃ i, A i j ≠ 0) :
    ∃ p : Equiv.Perm ι, ∀ i, ¬ Forbidden A i (p i) := by
  classical
  have hall : ∀ S : Finset ι, S.card ≤ ({j | ∃ i ∈ S, ¬ Forbidden A i j} : Finset ι).card := by
    intro S
    let T : Finset ι := univ.filter fun j => ∃ i ∈ S, ¬ Forbidden A i j
    change S.card ≤ T.card
    by_contra! hbad
    let U : Finset ι := univ \ T
    have hu : U.card = Fintype.card ι - T.card := by
      rw [card_sdiff (subset_univ T), card_univ]
    have fs (i) (hi : i ∈ S) (j) (hj : j ∈ U) : Forbidden A i j := by
      by_contra! hz
      exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _, i, hi, hz⟩)
    have hsN : S.card ≤ Fintype.card ι := card_le_univ S
    have htN : T.card ≤ Fintype.card ι := card_le_univ T
    have hs : 2 ≤ S.card := by
      by_cases hs : 2 ≤ S.card
      · exact hs
      exfalso
      obtain ⟨i, hi⟩ := card_pos.mp (show 0 < S.card by omega)
      obtain ⟨j, hj⟩ := hrow i
      have hjT : j ∈ T := mem_filter.mpr ⟨mem_univ _, i, hi, fun h => hj h.1⟩
      have := card_pos.mpr (show T.Nonempty from ⟨j, hjT⟩)
      omega
    have hu2 : 2 ≤ U.card := by
      by_cases hh : 2 ≤ U.card
      · exact hh
      exfalso
      obtain ⟨j, hj⟩ := card_pos.mp (show 0 < U.card by omega)
      have hSuniv : S = univ := eq_of_subset_of_card_le (subset_univ S) (by rw [card_univ]; omega)
      obtain ⟨i, hi⟩ := hcol j
      exact hi (fs i (by simp [hSuniv]) j hj).1
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨j, hj⟩ := card_pos.mp (show 0 < U.card by omega)
    obtain ⟨i', hi'⟩ := card_pos.mp (show 0 < (S.erase i).card by rw [card_erase_of_mem hi]; omega)
    obtain ⟨j', hj'⟩ := card_pos.mp (show 0 < (U.erase j).card by rw [card_erase_of_mem hj]; omega)
    rcases (fs i hi j hj).2 with h | h
    · exact (mem_erase.mp hj').1 (h j' (fs i hi j' (mem_of_mem_erase hj')).1)
    · exact (mem_erase.mp hi').1 (h i' (fs i' (mem_of_mem_erase hi') j hj).1)
  obtain ⟨f, hf, hA⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective
    (fun i j => ¬ Forbidden A i j)).mp hall
  exact ⟨Equiv.ofBijective f ⟨hf, (Finite.injective_iff_surjective).mp hf⟩, hA⟩

theorem transport {κ : Type*} [Fintype κ] [DecidableEq κ] (a : ι → ℕ) (b : κ → ℕ)
    (h : ∑ i, a i = ∑ j, b j) :
    ∃ Z : ι → κ → ℕ, (∀ i, ∑ j, Z i j = a i) ∧ (∀ j, ∑ i, Z i j = b j) := by
  generalize hn : (∑ i, a i) = n at h
  induction n generalizing a b with
  | zero =>
    have ha : ∀ i, a i = 0 := fun i => Nat.eq_zero_of_le_zero (hn ▸
      single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i))
    have hb : ∀ j, b j = 0 := fun j => Nat.eq_zero_of_le_zero (h.symm ▸
      single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ j))
    exact ⟨fun _ _ => 0, by simp [ha], by simp [hb]⟩
  | succ n ih =>
    obtain ⟨i, hi⟩ : ∃ i, 0 < a i := by
      by_contra! hh
      have he : ∀ i, a i = 0 := fun i => Nat.eq_zero_of_le_zero (hh i)
      simp [he] at hn
    obtain ⟨j, hj⟩ : ∃ j, 0 < b j := by
      by_contra! hh
      have he : ∀ j, b j = 0 := fun j => Nat.eq_zero_of_le_zero (hh j)
      simp [he] at h
    let a' k := a k - (if k = i then 1 else 0)
    let b' k := b k - (if k = j then 1 else 0)
    have ha (k) : a k = a' k + (if k = i then 1 else 0) := by
      dsimp [a']; split <;> rename_i hk
      · subst k; omega
      · omega
    have hb (k) : b k = b' k + (if k = j then 1 else 0) := by
      dsimp [b']; split <;> rename_i hk
      · subst k; omega
      · omega
    have sa : ∑ k, a' k = n := by
      simp_rw [ha] at hn
      rw [sum_add_distrib] at hn
      simp at hn
      omega
    have sb : ∑ k, b' k = n := by
      simp_rw [hb] at h
      rw [sum_add_distrib] at h
      simp at h
      omega
    obtain ⟨Z, zr, zc⟩ := ih a' b' sa sb.symm
    refine ⟨fun k l => Z k l + if k = i ∧ l = j then 1 else 0, ?_, ?_⟩
    · intro k
      rw [sum_add_distrib, zr, ha k]
      by_cases hk : k = i <;> simp [hk]
    · intro l
      rw [sum_add_distrib, zc, hb l]
      by_cases hl : l = j <;> simp [hl]

end Matching

open Finset in
/-- Complete bounded positive and negative parts with the same matrix, then split.
The assumptions capture exactly the line differences and the positive upper bound. -/
theorem signed_decompose {n p q : ℕ} (X Y : Fin n → Fin n → ℕ)
    (hr : ∀ i, (∑ j, X i j) + q = (∑ j, Y i j) + p)
    (hc : ∀ j, (∑ i, X i j) + q = (∑ i, Y i j) + p)
    (br : ∀ i, (∑ j, X i j) ≤ p) (bc : ∀ j, (∑ i, X i j) ≤ p) :
    Representable (fun i j => (X i j : ZMod 3) - Y i j) (p+q) := by
  let a i := p - ∑ j, X i j
  let b j := p - ∑ i, X i j
  have ar i : a i + ∑ j, X i j = p := Nat.sub_add_cancel (br i)
  have bc' j : b j + ∑ i, X i j = p := Nat.sub_add_cancel (bc j)
  have htot : ∑ i, a i = ∑ j, b j := by
    have h₁ : (∑ i, (a i + ∑ j, X i j)) = ∑ _ : Fin n, p :=
      sum_congr rfl (fun i _ => ar i)
    have h₂ : (∑ j, (b j + ∑ i, X i j)) = ∑ _ : Fin n, p :=
      sum_congr rfl (fun j _ => bc' j)
    rw [sum_add_distrib, sum_comm (f := X)] at h₁
    rw [sum_add_distrib] at h₂
    omega
  obtain ⟨Z, zr, zc⟩ := transport a b htot
  obtain ⟨f, hf⟩ := regular_decompose (fun i j => X i j + Z i j) p
    (fun i => by rw [sum_add_distrib, zr, add_comm]; exact ar i)
    (fun j => by rw [sum_add_distrib, zc, add_comm]; exact bc' j)
  obtain ⟨g, hg⟩ := regular_decompose (fun i j => Y i j + Z i j) q
    (fun i => by rw [sum_add_distrib, zr]; have := hr i; have := ar i; omega)
    (fun j => by rw [sum_add_distrib, zc]; have := hc j; have := bc' j; omega)
  refine ⟨Fin.addCases f g, Fin.addCases (fun _ => 1) (fun _ => -1), fun i j => ?_⟩
  have hf' := congrArg (fun x : ℕ => (x : ZMod 3)) (hf i j)
  have hg' := congrArg (fun x : ℕ => (x : ZMod 3)) (hg i j)
  push_cast [permEntry, apply_ite] at hf' hg'
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, one_mul, neg_one_mul, sum_neg_distrib]
  rw [← hf', ← hg']
  ring

open Finset in
/-- A finite fractional allocation with integral quotas admits a supported integral
allocation. The weights are scaled by `scale` to avoid rational arithmetic. -/
theorem integral_allocation {E V : Type*} [Fintype E] [Fintype V]
    (w : E → V → ℕ) (quota : V → ℕ) (scale : ℕ) (hp : 0 < scale)
    (hr : ∀ e, ∑ v, w e v = scale)
    (hc : ∀ v, ∑ e, w e v = quota v * scale) :
    ∃ f : E ≃ (Σ v : V, Fin (quota v)), ∀ e, 0 < w e (f e).1 := by
  classical
  have hall : ∀ S : Finset E,
      S.card ≤ ({u : Σ v : V, Fin (quota v) | ∃ e ∈ S, 0 < w e u.1} : Finset _).card := by
    intro S
    let T : Finset V := univ.filter fun v => ∃ e ∈ S, 0 < w e v
    have ht : ({u : Σ v : V, Fin (quota v) | ∃ e ∈ S, 0 < w e u.1} : Finset _) =
        T.sigma (fun v => (univ : Finset (Fin (quota v)))) := by
      ext u
      rcases u with ⟨v, k⟩
      simp [T]
    rw [ht, card_sigma]
    simp only [card_univ, Fintype.card_fin]
    have restrict (e : E) (he : e ∈ S) : ∑ v ∈ T, w e v = scale := by
      rw [← hr e]
      exact sum_subset (filter_subset _ _) (fun v _ hv => by
        have hz : ¬ 0 < w e v := fun h => hv (mem_filter.mpr ⟨mem_univ _, e, he, h⟩)
        omega)
    have hle : S.card * scale ≤ (∑ v ∈ T, quota v) * scale := by
      calc
        S.card * scale = ∑ e ∈ S, ∑ v ∈ T, w e v := by
          rw [sum_congr rfl restrict]
          simp
        _ = ∑ v ∈ T, ∑ e ∈ S, w e v := sum_comm
        _ ≤ ∑ v ∈ T, ∑ e : E, w e v :=
          sum_le_sum fun _ _ => sum_le_sum_of_subset (subset_univ S)
        _ = (∑ v ∈ T, quota v) * scale := by simp_rw [hc, sum_mul]
    exact Nat.le_of_mul_le_mul_right hle hp
  obtain ⟨f, hf, hsupport⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective
    (fun e (u : Σ v : V, Fin (quota v)) => 0 < w e u.1)).mp hall
  have heq : Fintype.card E * scale = (∑ v, quota v) * scale := by
    calc
      _ = ∑ e : E, ∑ v, w e v := by simp [hr]
      _ = ∑ v, ∑ e : E, w e v := sum_comm
      _ = _ := by simp_rw [hc, sum_mul]
  have hcard : Fintype.card E = Fintype.card (Σ v : V, Fin (quota v)) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact le_antisymm (Nat.le_of_mul_le_mul_right heq.le hp)
      (Nat.le_of_mul_le_mul_right heq.ge hp)
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩),
    hsupport⟩

open Finset in
theorem allocation_counts {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (quota : V → ℕ) (f : E ≃ (Σ v : V, Fin (quota v))) (v : V) :
    ∑ e, (if (f e).1 = v then 1 else 0 : ℕ) = quota v := by
  rw [f.sum_comp (fun u => (if u.1 = v then 1 else 0 : ℕ)), Fintype.sum_sigma]
  trans ∑ u, (if u = v then quota u else 0)
  · apply sum_congr rfl
    intro u _
    split <;> simp_all
  · simp

open Finset in
/-- Round residual edge flows, scaled by a positive integer. `quota` includes one
unit at each head before flow is assigned, so conservation becomes an allocation. -/
theorem round_residual {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (tail head : E → V) (hne : ∀ e, tail e ≠ head e)
    (rem : E → ℕ) (scale : ℕ) (hp : 0 < scale) (hm : ∀ e, rem e < scale)
    (quota : V → ℕ)
    (hq : ∀ v, ∑ e, ((if tail e = v then rem e else 0) +
                           (if head e = v then scale - rem e else 0)) = quota v * scale) :
    ∃ x : E → ℕ, (∀ e, x e ≤ 1) ∧ (∀ e, rem e = 0 → x e = 0) ∧
      ∀ v, ∑ e, ((if tail e = v then x e else 0) +
                     (if head e = v then 1 - x e else 0)) = quota v := by
  classical
  let w e v := (if tail e = v then rem e else 0) +
    (if head e = v then scale - rem e else 0)
  have hr (e : E) : ∑ v, w e v = scale := by
    dsimp [w]
    rw [sum_add_distrib]
    simp only [sum_ite_eq, mem_univ, if_true]
    have := hm e
    omega
  obtain ⟨f, hf⟩ := integral_allocation w quota scale hp hr hq
  let x e : ℕ := if (f e).1 = tail e then 1 else 0
  have hsupport (e : E) : (f e).1 = tail e ∨ (f e).1 = head e := by
    by_cases ht : (f e).1 = tail e
    · exact Or.inl ht
    by_cases hh : (f e).1 = head e
    · exact Or.inr hh
    have := hf e
    simp [w, Ne.symm ht, Ne.symm hh] at this
  refine ⟨x, fun e => by dsimp [x]; split <;> omega, ?_, ?_⟩
  · intro e hz
    by_cases ht : (f e).1 = tail e
    · have := hf e
      simp [w, ht, hz, Ne.symm (hne e)] at this
    · simp [x, ht]
  · intro v
    rw [← allocation_counts quota f v]
    apply sum_congr rfl
    intro e _
    rcases hsupport e with h | h
    · simp [x, h]
    · simp [x, h, Ne.symm (hne e)]

open Finset in
def netFlow {E V : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (x : E → ℕ) (v : V) : ℤ :=
  ∑ e, ((if tail e = v then (x e : ℤ) else 0) - (if head e = v then (x e : ℤ) else 0))

open Finset in
/-- A scaled nonnegative flow whose net balances are integral after division
can be rounded between the floor and ceiling on every edge. -/
theorem round_flow {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (tail head : E → V) (hne : ∀ e, tail e ≠ head e)
    (c : E → ℕ) (scale : ℕ) (hp : 0 < scale) (balance : V → ℤ)
    (hbal : ∀ v, netFlow tail head c v = (scale : ℤ) * balance v) :
    ∃ x : E → ℕ, (∀ e, c e / scale ≤ x e ∧ x e ≤ c e / scale + (if c e % scale = 0 then 0 else 1)) ∧
      ∀ v, netFlow tail head x v = balance v := by
  let low e := c e / scale
  let rem e := c e % scale
  let heads v := ∑ e, (if head e = v then 1 else 0 : ℕ)
  let target v := balance v - netFlow tail head low v
  have hdvd (e : E) : c e = scale * low e + rem e := by
    exact (Nat.div_add_mod (c e) scale).symm
  have hl (v : V) : netFlow tail head c v = (scale : ℤ) * netFlow tail head low v +
      netFlow tail head rem v := by
    unfold netFlow
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    rw [hdvd e]
    push_cast
    split_ifs <;> ring
  have hrem (v : V) : netFlow tail head rem v = (scale : ℤ) * target v := by
    have h := hl v
    rw [hbal v] at h
    dsimp [target]
    rw [mul_sub]
    omega
  have hm (e : E) : rem e < scale := Nat.mod_lt _ hp
  let weights v := ∑ e, ((if tail e = v then rem e else 0) +
                        (if head e = v then scale - rem e else 0))
  have hweight (v : V) : (weights v : ℤ) = (scale : ℤ) * ((heads v : ℤ) + target v) := by
    dsimp [weights]
    push_cast [Nat.cast_sub (le_of_lt (hm _)), apply_ite]
    rw [mul_add, ← hrem]
    unfold heads netFlow
    push_cast [apply_ite]
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    split_ifs <;> ring
  let quota v := ((heads v : ℤ) + target v).toNat
  have hquota (v : V) : (quota v : ℤ) = (heads v : ℤ) + target v := by
    apply Int.toNat_of_nonneg
    have heq := hweight v
    have hpos : 0 < (scale : ℤ) := by exact_mod_cast hp
    exact nonneg_of_mul_nonneg_right (by rw [← heq]; positivity) hpos
  have hq (v : V) : weights v = quota v * scale := by
    have heq : (weights v : ℤ) = (quota v : ℤ) * (scale : ℤ) := by
      rw [hweight, hquota, mul_comm]
    exact_mod_cast heq
  obtain ⟨y, hy, hz, hyq⟩ := round_residual tail head hne rem scale hp hm quota hq
  refine ⟨fun e => low e + y e, fun e => ?_, fun v => ?_⟩
  · change low e ≤ low e + y e ∧ low e + y e ≤ low e + (if rem e = 0 then 0 else 1)
    by_cases hzero : rem e = 0
    · simp [hzero, hz e hzero]
    · simpa [hzero] using hy e
  · have hsum : netFlow tail head (fun e => low e + y e) v =
        netFlow tail head low v + netFlow tail head y v := by
      unfold netFlow
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      push_cast
      split_ifs <;> ring
    have hyNet : (quota v : ℤ) = (heads v : ℤ) + netFlow tail head y v := by
      rw [← hyq v]
      push_cast [Nat.cast_sub (hy _), apply_ite]
      unfold heads netFlow
      push_cast [apply_ite]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      split_ifs <;> ring
    rw [hquota] at hyNet
    rw [hsum]
    dsimp [target] at hyNet
    omega

section Layered
open Finset
variable {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
  [DecidableEq I] [DecidableEq J] [DecidableEq S]

abbrev LayerEdge (I J S : Type*) := (I × S) ⊕ ((I × J) ⊕ (J × S))
abbrev LayerVertex (I J S : Type*) := I ⊕ ((I × S) ⊕ ((J × S) ⊕ J))

def layerTail (sym : I → J → S) : LayerEdge I J S → LayerVertex I J S
  | .inl a => .inl a.1
  | .inr (.inl a) => .inr (.inl (a.1, sym a.1 a.2))
  | .inr (.inr a) => .inr (.inr (.inl a))

def layerHead (sym : I → J → S) : LayerEdge I J S → LayerVertex I J S
  | .inl a => .inr (.inl a)
  | .inr (.inl a) => .inr (.inr (.inl (a.2, sym a.1 a.2)))
  | .inr (.inr a) => .inr (.inr (.inr a.1))

def layerValues (r : I → S → ℕ) (m : I → J → ℕ) (c : J → S → ℕ) :
    LayerEdge I J S → ℕ
  | .inl a => r a.1 a.2
  | .inr (.inl a) => m a.1 a.2
  | .inr (.inr a) => c a.1 a.2

theorem layer_net (sym : I → J → S) (r : I → S → ℕ) (m : I → J → ℕ) (c : J → S → ℕ)
    (v : LayerVertex I J S) : netFlow (layerTail sym) (layerHead sym) (layerValues r m c) v =
    match v with
    | .inl i => ∑ s, (r i s : ℤ)
    | .inr (.inl (i,s)) => (∑ j, if sym i j = s then (m i j : ℤ) else 0) - r i s
    | .inr (.inr (.inl (j,s))) => (c j s : ℤ) - (∑ i, if sym i j = s then (m i j : ℤ) else 0)
    | .inr (.inr (.inr j)) => -(∑ s, (c j s : ℤ)) := by
  rcases v with i | (⟨i,s⟩ | (⟨j,s⟩ | j))
  · simp [netFlow, Fintype.sum_sum_type, Fintype.sum_prod_type, layerTail, layerHead, layerValues,
      ← sum_ite, sum_ite_eq']
  · simp [netFlow, Fintype.sum_sum_type, Fintype.sum_prod_type, layerTail, layerHead, layerValues,
      Prod.mk.injEq, ite_and, ← sum_ite, sum_ite_eq', sub_eq_add_neg, add_comm]
  · simp [netFlow, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type_right,
      layerTail, layerHead, layerValues, Prod.mk.injEq, ite_and, ← sum_ite, sum_ite_eq',
      sum_neg_distrib, sub_eq_add_neg, add_comm]
  · simp [netFlow, Fintype.sum_sum_type, Fintype.sum_prod_type, layerTail, layerHead, layerValues,
      ← sum_ite, sum_ite_eq', sum_neg_distrib]

omit [DecidableEq I] in
theorem sum_symbols {K : Type*} [Fintype K] (sym : K → S) (x : K → ℕ) :
    ∑ s : S, ∑ k, (if sym k = s then x k else 0) = ∑ k, x k := by
  rw [sum_comm]
  simp

def Rounds (scale before after : ℕ) : Prop :=
  before / scale ≤ after ∧ after ≤ before / scale + (if before % scale = 0 then 0 else 1)

/-- The draft's rounding step. Row and column totals are preserved, with
individual cells and each symbol subtotal rounded within their own interval. -/
theorem round_matrix (sym : I → J → S) (C : I → J → ℕ) (scale : ℕ) (hp : 0 < scale)
    (r : I → ℕ) (c : J → ℕ)
    (hr : ∀ i, ∑ j, C i j = scale * r i) (hc : ∀ j, ∑ i, C i j = scale * c j) :
    ∃ H : I → J → ℕ, (∀ i j, Rounds scale (C i j) (H i j)) ∧
      (∀ i, ∑ j, H i j = r i) ∧ (∀ j, ∑ i, H i j = c j) ∧
      (∀ i s, Rounds scale (∑ j, if sym i j = s then C i j else 0)
                         (∑ j, if sym i j = s then H i j else 0)) ∧
      (∀ j s, Rounds scale (∑ i, if sym i j = s then C i j else 0)
                         (∑ i, if sym i j = s then H i j else 0)) := by
  let R i s := ∑ j, if sym i j = s then C i j else 0
  let D j s := ∑ i, if sym i j = s then C i j else 0
  let b : LayerVertex I J S → ℤ
    | .inl i => r i
    | .inr (.inl _) => 0
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr j)) => -(c j : ℤ)
  have hne : ∀ e, layerTail sym e ≠ layerHead sym e := by
    rintro (e | (e | e)) <;> simp [layerTail, layerHead]
  have hbal v : netFlow (layerTail sym) (layerHead sym) (layerValues R C D) v =
      (scale : ℤ) * b v := by
    rw [layer_net]
    rcases v with i | (⟨i,s⟩ | (⟨j,s⟩ | j))
    · change ∑ s, (R i s : ℤ) = (scale : ℤ) * r i
      have he := (sum_symbols (sym i) (C i)).trans (hr i)
      exact_mod_cast he
    · simp only [b, mul_zero]
      change (∑ j, if sym i j = s then (C i j : ℤ) else 0) - (R i s : ℤ) = 0
      push_cast [R, apply_ite]
      ring
    · simp only [b, mul_zero]
      change (D j s : ℤ) - (∑ i, if sym i j = s then (C i j : ℤ) else 0) = 0
      push_cast [D, apply_ite]
      ring
    · change -(∑ s, (D j s : ℤ)) = _
      have he := (sum_symbols (fun i => sym i j) (fun i => C i j)).trans (hc j)
      have he' : (∑ s, (D j s : ℤ)) = (scale : ℤ) * c j := by exact_mod_cast he
      rw [he']
      simp [b]
  obtain ⟨x, hx, hb⟩ := round_flow (layerTail sym) (layerHead sym) hne
    (layerValues R C D) scale hp b hbal
  let R' i s := x (.inl (i,s))
  let H i j := x (.inr (.inl (i,j)))
  let D' j s := x (.inr (.inr (j,s)))
  have hx' : x = layerValues R' H D' := by
    funext e
    rcases e with (e | (e | e)) <;> rfl
  have edges := hb
  rw [hx'] at edges
  simp only [layer_net] at edges
  have hs i s : ∑ j, (if sym i j = s then H i j else 0) = R' i s := by
    have he := edges (.inr (.inl (i,s)))
    simp only [b, mul_zero] at he
    have he' := sub_eq_zero.mp he
    exact_mod_cast he'
  have ht j s : ∑ i, (if sym i j = s then H i j else 0) = D' j s := by
    have he := edges (.inr (.inr (.inl (j,s))))
    simp only [b, mul_zero] at he
    have he' := (sub_eq_zero.mp he).symm
    exact_mod_cast he'
  refine ⟨H, fun i j => hx (.inr (.inl (i,j))), ?_, ?_, ?_, ?_⟩
  · intro i
    have he := edges (.inl i)
    simp only [b] at he
    rw [← sum_symbols (sym i) (H i)]
    simp_rw [hs]
    exact_mod_cast he
  · intro j
    have he := edges (.inr (.inr (.inr j)))
    simp only [b, mul_neg, neg_inj] at he
    rw [← sum_symbols (fun i => sym i j) (fun i => H i j)]
    simp_rw [ht]
    exact_mod_cast he
  · intro i s
    rw [hs]
    exact hx (.inl (i,s))
  · intro j s
    rw [ht]
    exact hx (.inr (.inr (j,s)))

end Layered

theorem residue_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  have h : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  exact h a

def negRep (a : ZMod 3) : ℕ := if a = 1 then 2 else if a = 2 then 1 else 0

theorem negRep_cast (a : ZMod 3) : (negRep a : ZMod 3) = -a := by
  rcases residue_cases a with h | h | h <;> rw [h] <;> decide

def liftPos (a : ZMod 3) (h : ℕ) := if h = 1 then 3 - negRep a else 0
def liftNeg (a : ZMod 3) (h : ℕ) := if h = 0 then negRep a else 0

theorem lift_parts (a : ZMod 3) (h : ℕ) (hb : h ≤ 1) :
    (liftPos a h : ℤ) - liftNeg a h = 3*(h : ℤ) - negRep a := by
  have hh : h = 0 ∨ h = 1 := by omega
  rcases hh with hv | hv <;> rw [hv] <;>
    rcases residue_cases a with ha | ha | ha <;> rw [ha] <;> decide

open Finset in
theorem lift_line {n d T : ℕ} (a : Fin n → ZMod 3) (h : Fin n → ℕ)
    (hd : d ≤ 1) (hb : ∀ k, h k ≤ 1)
    (ht : ∑ k, h k = T) (hu : 3*T = (∑ k, negRep (a k)) + d)
    (h1 : (2*(∑ k, if a k = 1 then 1 else 0))/3 ≤ (∑ k, if a k = 1 then h k else 0))
    (h0 : (∑ k, if a k = 0 then h k else 0) ≤ d)
    (hz : (∑ k, (if a k = 0 then 1 else 0 : ℕ)) ≤ 1 → (∑ k, if a k = 0 then h k else 0) = 0) :
    (∑ k, liftPos (a k) (h k)) ≤ (2*n+2+2*d)/3 ∧
    (∑ k, (liftPos (a k) (h k) : ℤ)) - (∑ k, (liftNeg (a k) (h k) : ℤ)) = d := by
  let cnt (s : ZMod 3) := ∑ k, (if a k = s then 1 else 0 : ℕ)
  let ones (s : ZMod 3) := ∑ k, if a k = s then h k else 0
  have hcnt : cnt 1 + cnt 2 + cnt 0 = n := by
    unfold cnt
    simp only [← sum_add_distrib]
    trans ∑ _ : Fin n, (1 : ℕ)
    · apply sum_congr rfl
      intro k _
      rcases residue_cases (a k) with ha | ha | ha <;> rw [ha] <;> decide
    · simp
  have hones : T = ones 1 + ones 2 + ones 0 := by
    rw [← ht]
    unfold ones
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rcases residue_cases (a k) with ha | ha | ha <;> simp (config := {decide := true}) [ha]
  have hB : ∑ k, negRep (a k) = 2*cnt 1 + cnt 2 := by
    unfold cnt
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rcases residue_cases (a k) with ha | ha | ha <;> rw [ha] <;> decide
  have hP : ∑ k, liftPos (a k) (h k) = ones 1 + 2*ones 2 + 3*ones 0 := by
    unfold ones
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    have hh : h k = 0 ∨ h k = 1 := by have := hb k; omega
    rcases hh with hv | hv <;> rw [hv] <;>
      rcases residue_cases (a k) with ha | ha | ha <;> rw [ha] <;> decide
  refine ⟨?_, ?_⟩
  · rw [hP]
    have hT : 3*T = 2*cnt 1 + cnt 2 + d := by rwa [hB] at hu
    change (2*cnt 1)/3 ≤ ones 1 at h1
    change ones 0 ≤ d at h0
    change cnt 0 ≤ 1 → ones 0 = 0 at hz
    have hCases : d = 0 ∨ d = 1 := by omega
    rcases hCases with hzero | hone
    · have hh := line_bound_zero (cnt 1) (cnt 2) (cnt 0) (ones 1) (ones 2) (ones 0) T
        (by omega) hones h1 (by omega)
      rw [hcnt] at hh
      simpa [hzero] using hh
    · have hh := line_bound_one (cnt 1) (cnt 2) (cnt 0) (ones 1) (ones 2) (ones 0) T
        (by omega) hones h1 (by omega) hz
      rw [hcnt] at hh
      omega
  · rw [← sum_sub_distrib]
    simp_rw [lift_parts _ _ (hb _)]
    rw [sum_sub_distrib, ← mul_sum]
    push_cast [← Nat.cast_sum]
    have he : (3 : ℤ)*T = (∑ k, (negRep (a k) : ℤ)) + d := by exact_mod_cast hu
    have ht' : (∑ k, (h k : ℤ)) = T := by exact_mod_cast ht
    omega

open Finset in
theorem certify_line {n d T : ℕ} (a : Fin n → ZMod 3) (e h : Fin n → ℕ)
    (hd : d ≤ 1) (he : ∑ k, e k = d)
    (havoid : ∀ k, a k = 0 → (∀ l, a l = 0 → l = k) → e k = 0)
    (ht : ∑ k, h k = T) (hu : 3*T = (∑ k, negRep (a k)) + d)
    (hb : ∀ k, Rounds 3 (negRep (a k) + e k) (h k))
    (h1 : Rounds 3 (∑ k, if a k = 1 then negRep (a k) + e k else 0)
                   (∑ k, if a k = 1 then h k else 0)) :
    (∑ k, liftPos (a k) (h k)) ≤ (2*n+2+2*d)/3 ∧
    (∑ k, (liftPos (a k) (h k) : ℤ)) - (∑ k, (liftNeg (a k) (h k) : ℤ)) = d := by
  have hCe k : negRep (a k) + e k ≤ 3 := by
    have hk := single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (mem_univ k)
    rw [he] at hk
    have hB : negRep (a k) ≤ 2 := by
      unfold negRep
      split_ifs <;> omega
    omega
  have hUpper k : h k ≤ 1 ∧ h k ≤ negRep (a k) + e k := by
    have hu := (hb k).2
    have hc := hCe k
    generalize hx : negRep (a k) + e k = x at hc hu ⊢
    interval_cases x <;> norm_num at hu ⊢ <;> omega
  have hle1 : 2*(∑ k, (if a k = 1 then 1 else 0 : ℕ)) ≤
      ∑ k, if a k = 1 then negRep (a k) + e k else 0 := by
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    by_cases hk : a k = 1 <;> simp [hk, negRep]
  have hle0 : (∑ k, if a k = 0 then h k else 0) ≤ ∑ k, e k := by
    apply sum_le_sum
    intro k _
    by_cases hk : a k = 0
    · have hz : negRep (a k) = 0 := by rw [hk]; decide
      have hh := (hUpper k).2
      rw [hz, zero_add] at hh
      simpa [hk] using hh
    · simp [hk]
  apply lift_line a h hd (fun k => (hUpper k).1) ht hu
    (le_trans (Nat.div_le_div_right hle1) h1.1) (hle0.trans_eq he)
  intro hn
  have hc : (univ.filter fun k => a k = 0).card ≤ 1 := by
    simpa [sum_boole] using hn
  apply sum_eq_zero
  intro k _
  by_cases hk : a k = 0
  · have huq (l) (hl : a l = 0) : l = k :=
      card_le_one.mp hc l (mem_filter.mpr ⟨mem_univ _, hl⟩) k (mem_filter.mpr ⟨mem_univ _, hk⟩)
    have hz : negRep (a k) = 0 := by rw [hk]; decide
    have hh := (hUpper k).2
    rw [hz, havoid k hk huq, zero_add] at hh
    simpa [hk] using hh
  · simp [hk]

open Finset in
theorem representable_mono {n r s : ℕ} {A : Fin n → Fin n → ZMod 3}
    (h : Representable A r) (hrs : r ≤ s) : Representable A s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrs
  obtain ⟨f, c, h⟩ := h
  refine ⟨Fin.addCases f (fun _ => Equiv.refl _), Fin.addCases c (fun _ => 0), ?_⟩
  intro i j
  rw [Fin.sum_univ_add]
  simpa using h i j

open Finset in
theorem representable_neg {n r : ℕ} {A : Fin n → Fin n → ZMod 3}
    (h : Representable A r) : Representable (fun i j => -A i j) r := by
  obtain ⟨f, c, h⟩ := h
  exact ⟨f, fun k => -c k, fun i j => by simp only [neg_mul, sum_neg_distrib, h i j]⟩

open Finset in
theorem draft_normalized {n d : ℕ} (A : Fin n → Fin n → ZMod 3) (hd : d ≤ 1)
    (hr : ∀ i, ∑ j, A i j = (d : ZMod 3)) (hc : ∀ j, ∑ i, A i j = (d : ZMod 3)) :
    let p := (2*n+2+2*d)/3
    Representable A (p + (p-d)) := by
  let p := (2*n+2+2*d)/3
  have hpd : d ≤ p := by dsimp [p]; omega
  obtain ⟨E, er, ec, ea⟩ : ∃ E : Fin n → Fin n → ℕ,
      (∀ i, ∑ j, E i j = d) ∧ (∀ j, ∑ i, E i j = d) ∧ (∀ i j, Forbidden A i j → E i j = 0) := by
    by_cases h0 : d = 0
    · exact ⟨fun _ _ => 0, by simp [h0], by simp [h0], by simp⟩
    have h1 : d = 1 := by omega
    have nonzero (f : Fin n → ZMod 3) (hf : ∑ k, f k = (d : ZMod 3)) : ∃ k, f k ≠ 0 := by
      by_contra! hh
      simp [hh, h1] at hf
    obtain ⟨P, hp⟩ := avoiding_perm A (fun i => nonzero _ (hr i)) (fun j => nonzero _ (hc j))
    refine ⟨permEntry P, fun i => h1 ▸ permEntry_row P i, fun j => h1 ▸ permEntry_col P j, ?_⟩
    intro i j hforbid
    unfold permEntry
    split
    · rename_i he
      exact (hp i (he.symm ▸ hforbid)).elim
    · rfl
  let C i j := negRep (A i j) + E i j
  have div_line (a : Fin n → ZMod 3) (e : Fin n → ℕ)
      (ha : ∑ k, a k = (d : ZMod 3)) (he : ∑ k, e k = d) :
      ∑ k, (negRep (a k) + e k) = 3*((∑ k, (negRep (a k) + e k))/3) := by
    have hz : ((∑ k, (negRep (a k) + e k) : ℕ) : ZMod 3) = 0 := by
      rw [sum_add_distrib, he]
      push_cast [negRep_cast]
      rw [sum_neg_distrib, ha, neg_add_cancel]
    obtain ⟨t, ht⟩ := (ZMod.natCast_zmod_eq_zero_iff_dvd _ 3).mp hz
    omega
  have rr i : ∑ j, C i j = 3*((∑ j, C i j)/3) := div_line _ _ (hr i) (er i)
  have cc j : ∑ i, C i j = 3*((∑ i, C i j)/3) := div_line _ _ (hc j) (ec j)
  obtain ⟨H, hb, hrr, hcc, hs, ht⟩ := round_matrix A C 3 (by decide) _ _ rr cc
  let X i j := liftPos (A i j) (H i j)
  let Y i j := liftNeg (A i j) (H i j)
  have pr i : (∑ j, X i j) ≤ p ∧ (∑ j, (X i j : ℤ)) - (∑ j, (Y i j : ℤ)) = d :=
    certify_line _ _ _ hd (er i) (fun j hz hu => ea i j ⟨hz, Or.inl hu⟩) (hrr i)
      (by rw [← rr i]; dsimp [C]; rw [sum_add_distrib, er i])
      (hb i) (hs i 1)
  have pc j : (∑ i, X i j) ≤ p ∧ (∑ i, (X i j : ℤ)) - (∑ i, (Y i j : ℤ)) = d :=
    certify_line _ _ _ hd (ec j) (fun i hz hu => ea i j ⟨hz, Or.inr hu⟩) (hcc j)
      (by rw [← cc j]; dsimp [C]; rw [sum_add_distrib, ec j])
      (fun i => hb i j) (ht j 1)
  have hrep := signed_decompose (q := p-d) X Y
    (fun i => by have h := (pr i).2; push_cast [← Nat.cast_sum] at h; omega)
    (fun j => by have h := (pc j).2; push_cast [← Nat.cast_sum] at h; omega)
    (fun i => (pr i).1) (fun j => (pc j).1)
  have hA : (fun i j => (X i j : ZMod 3) - Y i j) = A := by
    funext i j
    have he := single_le_sum (f := E i) (fun _ _ => Nat.zero_le _) (mem_univ j)
    rw [er i] at he
    have hB : negRep (A i j) ≤ 2 := by unfold negRep; split_ifs <;> omega
    have hh : H i j ≤ 1 := by
      have hu := (hb i j).2
      dsimp [C] at hu
      have hz : negRep (A i j) + E i j ≤ 3 := by omega
      generalize hEq : negRep (A i j) + E i j = z at hz hu
      interval_cases z <;> norm_num at hu <;> omega
    have ep := congrArg (fun z : ℤ => (z : ZMod 3)) (lift_parts (A i j) (H i j) hh)
    push_cast at ep
    change _ = _
    rw [show (X i j : ZMod 3) - Y i j = _ from ep]
    simp [show (3 : ZMod 3) = 0 by decide, negRep_cast]
  simpa only [hA] using hrep

theorem normalized_cost_bound (n d : ℕ) (hd : d ≤ 1) :
    let p := (2*n+2+2*d)/3
    p + (p-d) ≤ draftBound n := by
  dsimp
  have hd' : d = 0 ∨ d = 1 := by omega
  rcases hd' with h0 | h1
  · have h := zero_cost_bound n
    omega
  · have h := one_cost_bound n
    omega

open Finset in
theorem draft_verified : DraftClaim := by
  intro n _ A hA
  obtain ⟨d, hr, hc⟩ := hA
  rcases residue_cases d with h | h | h
  · refine representable_mono (draft_normalized (d := 0) A (by decide) ?_ ?_)
      (normalized_cost_bound n 0 (by decide))
    · simpa [h] using hr
    · simpa [h] using hc
  · refine representable_mono (draft_normalized (d := 1) A (by decide) ?_ ?_)
      (normalized_cost_bound n 1 (by decide))
    · simpa [h] using hr
    · simpa [h] using hc
  · have hrep := draft_normalized (d := 1) (fun i j => -A i j) (by decide)
      (fun i => by rw [sum_neg_distrib, hr i, h]; decide)
      (fun j => by rw [sum_neg_distrib, hc j, h]; decide)
    simpa using representable_mono (representable_neg hrep) (normalized_cost_bound n 1 (by decide))

theorem myerson_except_four (n : ℕ) (hn : 0 < n) (h4 : n ≠ 4)
    (A : Fin n → Fin n → ZMod 3) (hA : SemiMagic A) :
    Representable A ((3*n+1)/2) := by
  by_cases hl : 5 ≤ n
  · exact representable_mono (draft_verified n hn A hA) (bound_implies_myerson_for_large n hl)
  interval_cases n
  · exact representable_mono (order_one A) (by decide)
  · exact representable_mono (order_two A hA) (by decide)
  · exact representable_mono (draft_verified 3 hn A hA) (by decide)
  · exact (h4 rfl).elim

open Finset in
theorem order_four_zero (A : Fin 4 → Fin 4 → ZMod 3)
    (hr : ∀ i, ∑ j, A i j = 0) (hc : ∀ j, ∑ i, A i j = 0) : Representable A 6 :=
  draft_normalized (d := 0) A (by decide) (by simpa using hr) (by simpa using hc)

open Finset in
/-- Only the residue-one order-four case remains to obtain the original bound. -/
theorem myerson_iff_order_four_one : MyersonConjecture ↔
    ∀ A : Fin 4 → Fin 4 → ZMod 3, (∀ i, ∑ j, A i j = 1) → (∀ j, ∑ i, A i j = 1) →
      Representable A 6 := by
  constructor
  · intro h A hr hc
    exact h 4 (by decide) A ⟨1, hr, hc⟩
  · intro h n hn A hA
    by_cases h4 : n = 4
    · subst n
      obtain ⟨d, hr, hc⟩ := hA
      rcases residue_cases d with hd | hd | hd
      · exact order_four_zero A (by simpa [hd] using hr) (by simpa [hd] using hc)
      · exact h A (by simpa [hd] using hr) (by simpa [hd] using hc)
      · have hh := h (fun i j => -A i j)
          (fun i => by rw [sum_neg_distrib, hr i, hd]; decide)
          (fun j => by rw [sum_neg_distrib, hc j, hd]; decide)
        simpa using representable_neg hh
    · exact myerson_except_four n hn h4 A hA

#print axioms lift_congruence
#print axioms positive_identity
#print axioms line_bound_zero
#print axioms line_bound_one
#print axioms zero_cost_bound
#print axioms one_cost_bound
#print axioms bound_implies_myerson_for_large
#print axioms order_one
#print axioms order_two
#print axioms regular_supported_perm
#print axioms regular_decompose
#print axioms avoiding_perm
#print axioms transport
#print axioms signed_decompose
#print axioms integral_allocation
#print axioms round_residual
#print axioms round_flow
#print axioms layer_net
#print axioms round_matrix
#print axioms lift_line
#print axioms certify_line
#print axioms draft_verified
#print axioms myerson_except_four
#print axioms order_four_zero
#print axioms myerson_iff_order_four_one
#print MyersonConjecture
#print DraftClaim
end SemimagicAudit
