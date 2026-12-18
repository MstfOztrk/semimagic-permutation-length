import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Sqrt

/- From SemimagicAsymptotic419.lean and SemimagicAudit.lean (MstfOztrk),
   excerpted with imports narrowed and auxiliary lemmas made public. -/
namespace SemimagicAsymptotic
abbrev Square (m n : ℕ) := Fin n → Fin n → ZMod m

def SemiMagic {m n : ℕ} (A : Square m n) : Prop :=
  ∃ d : ZMod m,
    (∀ i, ∑ j, A i j = d) ∧ (∀ j, ∑ i, A i j = d)

def Representable {m n : ℕ} (A : Square m n) (r : ℕ) : Prop :=
  ∃ (p : Fin r → Equiv.Perm (Fin n)) (c : Fin r → ZMod m),
    ∀ i j, A i j = ∑ t, c t * (if p t i = j then 1 else 0)

def UniformBound (m n R : ℕ) : Prop :=
  ∀ A : Square m n, SemiMagic A → ∃ r ≤ R, Representable A r

noncomputable def B (m n : ℕ) : ℕ := sInf {R | UniformBound m n R}
/-- A positive-degree regular matrix over the naturals has a supported permutation. -/
theorem regular_supported_perm {n k : ℕ} (W : Fin n → Fin n → ℕ) (hk : 0 < k)
    (hr : ∀ i, ∑ j, W i j = k) (hc : ∀ j, ∑ i, W i j = k) :
    ∃ p : Equiv.Perm (Fin n), ∀ i, 0 < W i (p i) := by
  classical
  let adj (i : Fin n) := Finset.univ.filter (fun j => 0 < W i j)
  have hall (s : Finset (Fin n)) : s.card ≤ (s.biUnion adj).card := by
    let N := s.biUnion adj
    have restrict (i : Fin n) (hi : i ∈ s) : ∑ j ∈ N, W i j = k := by
      rw [Finset.sum_subset (Finset.subset_univ N)]
      · exact hr i
      · intro j _ hj
        by_contra h
        have hW : 0 < W i j := by omega
        exact hj (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩⟩)
    have hmul : s.card * k ≤ N.card * k := by
      calc
        _ = ∑ _ ∈ s, k := by simp
        _ = ∑ i ∈ s, ∑ j ∈ N, W i j := Finset.sum_congr rfl fun i hi => (restrict i hi).symm
        _ = ∑ j ∈ N, ∑ i ∈ s, W i j := Finset.sum_comm
        _ ≤ ∑ j ∈ N, k := by
          apply Finset.sum_le_sum
          intro j _
          rw [← hc j]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ s)
        _ = N.card * k := by simp
    exact Nat.le_of_mul_le_mul_right hmul hk
  obtain ⟨p, hp, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective adj).mp hall
  exact ⟨Equiv.ofBijective p ⟨hp, Finite.injective_iff_surjective.mp hp⟩,
    fun i => (Finset.mem_filter.mp (hmem i)).2⟩

/-- An integer matrix of constant nonnegative line sum is a sum of permutations. -/
theorem regular_decomposition {n k : ℕ} (W : Fin n → Fin n → ℕ)
    (hr : ∀ i, ∑ j, W i j = k) (hc : ∀ j, ∑ i, W i j = k) :
    ∃ p : Fin k → Equiv.Perm (Fin n), ∀ i j,
      W i j = ∑ t, if p t i = j then 1 else 0 := by
  classical
  induction k generalizing W with
  | zero =>
    refine ⟨Fin.elim0, fun i j => ?_⟩
    have h : W i j ≤ ∑ b, W i b :=
      Finset.single_le_sum (f := W i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    rw [hr i] at h
    simpa using (Nat.eq_zero_of_le_zero h)
  | succ k ih =>
    obtain ⟨p, hp⟩ := regular_supported_perm W (Nat.succ_pos k) hr hc
    let U (i j : Fin n) := if p i = j then (1 : ℕ) else 0
    let V (i j : Fin n) := W i j - U i j
    have hW (i j : Fin n) : V i j + U i j = W i j := by
      apply Nat.sub_add_cancel
      by_cases h : p i = j
      · simpa [U, h] using Nat.succ_le_of_lt (hp i)
      · simp [U, h]
    have hUr (i : Fin n) : ∑ j, U i j = 1 := by
      simp [U]
    have hUc (j : Fin n) : ∑ i, U i j = 1 := by
      rw [Finset.sum_eq_single (p.symm j)]
      · simp [U]
      · intro i _ hi
        have hne : p i ≠ j := fun he => hi (p.injective (he.trans (p.apply_symm_apply j).symm))
        simp [U, hne]
      · simp
    have hVr (i : Fin n) : ∑ j, V i j = k := by
      have h : (∑ j, V i j) + ∑ j, U i j = k + 1 := by
        rw [← Finset.sum_add_distrib, ← hr i]
        exact Finset.sum_congr rfl fun j _ => hW i j
      rw [hUr] at h
      omega
    have hVc (j : Fin n) : ∑ i, V i j = k := by
      have h : (∑ i, V i j) + ∑ i, U i j = k + 1 := by
        rw [← Finset.sum_add_distrib, ← hc j]
        exact Finset.sum_congr rfl fun i _ => hW i j
      rw [hUc] at h
      omega
    obtain ⟨q, hq⟩ := ih V hVr hVc
    refine ⟨Fin.lastCases p q, fun i j => ?_⟩
    rw [Fin.sum_univ_castSucc, ← hW i j, hq]
    simp [U]


/-- Equal nonnegative row and column quotas are realized by a matrix. -/
theorem transport {α β : Type*} [Fintype α] [Fintype β]
    (r : α → ℕ) (c : β → ℕ) (h : ∑ i, r i = ∑ j, c j) :
    ∃ W : α → β → ℕ, (∀ i, ∑ j, W i j = r i) ∧ (∀ j, ∑ i, W i j = c j) := by
  classical
  generalize hk : (∑ i, r i) = k
  induction k generalizing r c with
  | zero =>
    have hc : ∑ j, c j = 0 := h.symm.trans hk
    refine ⟨fun _ _ => 0, ?_, ?_⟩
    · intro i
      have hi : r i ≤ ∑ a, r a :=
        Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [hk] at hi
      simp [Nat.eq_zero_of_le_zero hi]
    · intro j
      have hj : c j ≤ ∑ b, c b :=
        Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      rw [hc] at hj
      simp [Nat.eq_zero_of_le_zero hj]
  | succ k ih =>
    have ha : ∃ i, 0 < r i := by
      by_contra! hn
      have hz : ∑ i, r i = 0 := Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (hn i))
      omega
    have hb : ∃ j, 0 < c j := by
      by_contra! hn
      have hz : ∑ j, c j = 0 := Finset.sum_eq_zero (fun j _ => Nat.eq_zero_of_le_zero (hn j))
      omega
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    let dr (i : α) := if i = a then (1 : ℕ) else 0
    let dc (j : β) := if j = b then (1 : ℕ) else 0
    let r' (i : α) := r i - dr i
    let c' (j : β) := c j - dc j
    have hR (i : α) : r' i + dr i = r i := by
      apply Nat.sub_add_cancel
      by_cases he : i = a
      · subst i
        simpa [dr] using Nat.succ_le_of_lt ha
      · simp [dr, he]
    have hC (j : β) : c' j + dc j = c j := by
      apply Nat.sub_add_cancel
      by_cases he : j = b
      · subst j
        simpa [dc] using Nat.succ_le_of_lt hb
      · simp [dc, he]
    have hsr : (∑ i, r' i) + 1 = ∑ i, r i := by
      rw [← show (∑ i, dr i) = 1 by simp [dr], ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => hR i
    have hsc : (∑ j, c' j) + 1 = ∑ j, c j := by
      rw [← show (∑ j, dc j) = 1 by simp [dc], ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => hC j
    obtain ⟨W, hr, hc⟩ := ih r' c' (by omega) (by omega)
    refine ⟨fun i j => W i j + dr i * dc j, ?_, ?_⟩
    · intro i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hr i]
      simpa [dc] using hR i
    · intro j
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hc j]
      simpa [dr] using hC j


/-- Fill deficits of a nonnegative matrix whose line sums are at most k. -/
theorem regular_completion {n k : ℕ} (W : Fin n → Fin n → ℕ)
    (hr : ∀ i, (∑ j, W i j) ≤ k) (hc : ∀ j, (∑ i, W i j) ≤ k) :
    ∃ Z : Fin n → Fin n → ℕ,
      (∀ i, ∑ j, Z i j = k - ∑ j, W i j) ∧
      (∀ j, ∑ i, Z i j = k - ∑ i, W i j) ∧
      (∀ i, ∑ j, (W i j + Z i j) = k) ∧
      (∀ j, ∑ i, (W i j + Z i j) = k) := by
  let r (i : Fin n) := k - ∑ j, W i j
  let c (j : Fin n) := k - ∑ i, W i j
  have hR (i : Fin n) : (∑ j, W i j) + r i = k := by
    exact Nat.add_sub_of_le (hr i)
  have hC (j : Fin n) : (∑ i, W i j) + c j = k := by
    exact Nat.add_sub_of_le (hc j)
  have htt : (∑ i, ∑ j, W i j) + ∑ i, r i = n * k := by
    rw [← Finset.sum_add_distrib]
    simp [hR]
  have htc : (∑ i, ∑ j, W i j) + ∑ j, c j = n * k := by
    rw [Finset.sum_comm (f := W), ← Finset.sum_add_distrib]
    simp [hC]
  obtain ⟨Z, hZr, hZc⟩ := transport r c (by omega)
  refine ⟨Z, hZr, hZc, fun i => ?_, fun j => ?_⟩
  · rw [Finset.sum_add_distrib, hZr]
    exact hR i
  · rw [Finset.sum_add_distrib, hZc]
    exact hC j
theorem rep_add {m n r s : ℕ} {A E : Square m n}
    (hA : Representable A r) (hE : Representable E s) :
    Representable (fun i j => A i j + E i j) (r + s) := by
  obtain ⟨p, c, hp⟩ := hA
  obtain ⟨q, d, hq⟩ := hE
  refine ⟨Fin.addCases p q, Fin.addCases c d, fun i j => ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, hp, hq]

theorem rep_scale {m n r : ℕ} {A : Square m n} (b : ZMod m)
    (hA : Representable A r) : Representable (fun i j => b * A i j) r := by
  obtain ⟨p, c, hp⟩ := hA
  refine ⟨p, fun t => b * c t, fun i j => ?_⟩
  change b * A i j = _
  rw [hp, Finset.mul_sum]
  simp only [mul_assoc]

theorem rep_sum {ι : Type*} {m n : ℕ} (s : Finset ι)
    (A : ι → Square m n) (p : ι → ℕ)
    (h : ∀ a ∈ s, Representable (A a) (p a)) :
    Representable (fun i j => ∑ a ∈ s, A a i j) (∑ a ∈ s, p a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨Fin.elim0, Fin.elim0, fun _ _ => ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact rep_add (h a (Finset.mem_insert_self _ _))
      (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))

theorem rep_semimagic {m n r : ℕ} {A : Square m n} (h : Representable A r) : SemiMagic A := by
  obtain ⟨p, c, h⟩ := h
  refine ⟨∑ t, c t, ?_, ?_⟩
  · intro i
    simp_rw [h]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one]
  · intro j
    simp_rw [h]
    rw [Finset.sum_comm]
    have one (t : Fin r) : (∑ i, if p t i = j then (1 : ZMod m) else 0) = 1 := by
      have hiff (i : Fin n) : p t i = j ↔ i = (p t).symm j := (p t).eq_symm_apply.symm
      simp [hiff]
    simp only [← Finset.mul_sum, one, mul_one]

theorem semimagic_sub {m n : ℕ} {A E : Square m n}
    (hA : SemiMagic A) (hE : SemiMagic E) : SemiMagic (fun i j => A i j - E i j) := by
  obtain ⟨a, ha, ha'⟩ := hA
  obtain ⟨e, he, he'⟩ := hE
  exact ⟨a-e, fun i => by rw [Finset.sum_sub_distrib, ha, he],
    fun j => by rw [Finset.sum_sub_distrib, ha', he']⟩

theorem rep_regular {m n p : ℕ} (b : ZMod m) (W : Fin n → Fin n → ℕ)
    (hr : ∀ i, ∑ j, W i j = p) (hc : ∀ j, ∑ i, W i j = p) :
    Representable (fun i j => b * (W i j : ZMod m)) p := by
  apply rep_scale
  obtain ⟨f, hf⟩ := regular_decomposition W hr hc
  refine ⟨f, fun _ => 1, fun i j => ?_⟩
  have H := congrArg (fun x : ℕ => (x : ZMod m)) (hf i j)
  simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, one_mul] using H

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
end SemimagicAsymptotic

