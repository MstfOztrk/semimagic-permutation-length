import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace SemimagicAsymptotic

open Filter
open scoped BigOperators Topology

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

def LowerBound (m : ℕ) : Prop :=
  ∀ n ≥ m, ∃ A : Square m n, SemiMagic A ∧
    ∀ r, Representable A r → 2 * (m - 1) * (n - 1) ≤ m * r

def UpperBound (m : ℕ) : Prop :=
  ∃ C : ℕ, ∀ n > 0, ∀ A : Square m n, SemiMagic A →
    ∃ r, Representable A r ∧ m * r ≤ 2 * (m - 1) * n + C

private theorem finite_bounds (m : ℕ) (hm : 2 ≤ m)
    (hl : LowerBound m) (hu : UpperBound m) :
    ∃ C : ℕ, ∀ n ≥ m,
      2 * (m - 1) * (n - 1) ≤ m * B m n ∧
      m * B m n ≤ 2 * (m - 1) * n + C := by
  obtain ⟨C, hC⟩ := hu
  refine ⟨C, fun n hn => ?_⟩
  let T := 2 * (m - 1) * n + C
  have ht : UniformBound m n (T / m) := by
    intro A hA
    obtain ⟨r, hr, hmr⟩ := hC n (by omega) A hA
    have hprod : r * m ≤ T := by simpa [T, Nat.mul_comm] using hmr
    exact ⟨r, (Nat.le_div_iff_mul_le (by omega)).2 hprod, hr⟩
  have hB : UniformBound m n (B m n) :=
    show B m n ∈ {R | UniformBound m n R} from
      Nat.sInf_mem (show {R | UniformBound m n R}.Nonempty from ⟨T / m, ht⟩)
  have hBT : B m n ≤ T / m := Nat.sInf_le ht
  obtain ⟨A, hA, hmin⟩ := hl n hn
  obtain ⟨r, hr, hrep⟩ := hB A hA
  constructor
  · exact (hmin r hrep).trans (Nat.mul_le_mul_left m hr)
  · simpa only [Nat.mul_comm (B m n) m] using
      (Nat.le_div_iff_mul_le (by omega : 0 < m)).1 hBT

/-- The limit follows from the two finite bounds. The finite bounds are explicit hypotheses. -/
theorem tendsto_B_div_of_bounds (m : ℕ) (hm : 2 ≤ m)
    (hl : LowerBound m) (hu : UpperBound m) :
    Tendsto (fun n : ℕ => (B m n : ℝ) / (n : ℝ)) atTop
      (𝓝 (2 - 2 / (m : ℝ))) := by
  obtain ⟨C, hC⟩ := finite_bounds m hm hl hu
  let a : ℝ := 2 - 2 / (m : ℝ)
  have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have ha : a * (m : ℝ) = 2 * ((m : ℝ) - 1) := by
    dsimp [a]
    field_simp; ring
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlow : Tendsto (fun n : ℕ => a - a * (n : ℝ)⁻¹) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).sub ((tendsto_const_nhds (x := a)).mul hinv)
  have hhigh : Tendsto (fun n : ℕ => a + ((C : ℝ) / m) * (n : ℝ)⁻¹) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add
      ((tendsto_const_nhds (x := (C : ℝ) / m)).mul hinv)
  apply hlow.squeeze' hhigh
  · filter_upwards [eventually_ge_atTop m] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have H := (hC n hn).1
    have H' : 2 * ((m : ℝ) - 1) * ((n : ℝ) - 1) ≤ (m : ℝ) * B m n := by
      have hcast : ((2 * (m - 1) * (n - 1) : ℕ) : ℝ) ≤ ((m * B m n : ℕ) : ℝ) := by
        exact_mod_cast H
      push_cast [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 1 ≤ n)] at hcast
      exact hcast
    have hquot : a * ((n : ℝ) - 1) ≤ (B m n : ℝ) := by
      apply (mul_le_mul_iff_of_pos_right hm').mp
      calc
        (a * ((n : ℝ) - 1)) * (m : ℝ) = (a * (m : ℝ)) * ((n : ℝ) - 1) := by ring
        _ ≤ (B m n : ℝ) * (m : ℝ) := by rw [ha, mul_comm (B m n : ℝ)]; exact H'
    apply (le_div_iff₀ hn').2
    calc
      (a - a * (n : ℝ)⁻¹) * (n : ℝ) = a * ((n : ℝ) - 1) := by
        field_simp; ring
      _ ≤ (B m n : ℝ) := hquot
  · filter_upwards [eventually_ge_atTop m] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have H := (hC n hn).2
    have H' : (m : ℝ) * B m n ≤ 2 * ((m : ℝ) - 1) * (n : ℝ) + C := by
      have hcast : ((m * B m n : ℕ) : ℝ) ≤ ((2 * (m - 1) * n + C : ℕ) : ℝ) := by
        exact_mod_cast H
      push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at hcast
      exact hcast
    have hquot : (B m n : ℝ) ≤ a * (n : ℝ) + (C : ℝ) / m := by
      apply (mul_le_mul_iff_of_pos_right hm').mp
      calc
        (B m n : ℝ) * (m : ℝ) ≤ 2 * ((m : ℝ) - 1) * (n : ℝ) + C := by
          rw [mul_comm (B m n : ℝ)]
          exact H'
        _ = (a * (n : ℝ) + (C : ℝ) / m) * (m : ℝ) := by
          rw [add_mul, div_mul_cancel₀ _ hm'.ne', mul_right_comm a, ha]
    apply (div_le_iff₀ hn').2
    calc
      (B m n : ℝ) ≤ a * (n : ℝ) + (C : ℝ) / m := hquot
      _ = (a + ((C : ℝ) / m) * (n : ℝ)⁻¹) * (n : ℝ) := by
        field_simp; ring


/-- Append a row and column so that every line sums to zero. -/
def zeroSumBorder {m k : ℕ} (A : Square m k) : Square m (k + 1) :=
  Fin.lastCases
    (Fin.lastCases (∑ i, ∑ j, A i j) (fun j => -∑ i, A i j))
    (fun i => Fin.lastCases (-∑ j, A i j) (A i))

theorem zeroSumBorder_semimagic {m k : ℕ} (A : Square m k) :
    SemiMagic (zeroSumBorder A) := by
  refine ⟨0, ?_, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last =>
      simp [zeroSumBorder, Fin.sum_univ_castSucc, Finset.sum_neg_distrib]
      rw [Finset.sum_comm (f := fun j i => A i j)]
      exact neg_add_cancel _
    | cast i => simp [zeroSumBorder, Fin.sum_univ_castSucc]
  · intro j
    induction j using Fin.lastCases with
    | last => simp [zeroSumBorder, Fin.sum_univ_castSucc, Finset.sum_neg_distrib]
    | cast j => simp [zeroSumBorder, Fin.sum_univ_castSucc]

/-- In the first block, row i is constant with residue i+1. -/
def lowerWitness (m k : ℕ) : Square m (k + 1) :=
  zeroSumBorder (fun i _ => (i.val + 1 : ℕ))

theorem lowerWitness_semimagic (m k : ℕ) : SemiMagic (lowerWitness m k) :=
  zeroSumBorder_semimagic _

theorem lowerWitness_entry (m k : ℕ) (i j : Fin k) :
    lowerWitness m k i.castSucc j.castSucc = ((i.val + 1 : ℕ) : ZMod m) := by
  simp [lowerWitness, zeroSumBorder]

#print axioms lowerWitness_semimagic
#print axioms lowerWitness_entry


private theorem one_hit {α : Type*} [DecidableEq α] (f : Fin k → α) (hf : Function.Injective f) (x : α) :
    (∑ i, if x = f i then (1 : ℕ) else 0) ≤ 1 := by
  classical
  by_cases h : ∃ i, x = f i
  · obtain ⟨j, hj⟩ := h
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro i _ hij
      have hh : x ≠ f i := fun he => hij (hf (he.symm.trans hj))
      simp [hh]
    · simp
  · simp [not_exists.mp h]

private theorem cell_hits {m r : ℕ} (a : ZMod m) (ha : a ≠ 0)
    (c : Fin r → ZMod m) (P : Fin r → Prop) [DecidablePred P]
    (hs : a = ∑ t, if P t then c t else 0) :
    2 ≤ (∑ t, if P t then (1 : ℕ) else 0) +
      (∑ t, if P t ∧ c t = a then (1 : ℕ) else 0) := by
  classical
  let T : Finset (Fin r) := Finset.univ.filter P
  have hT : (∑ t, if P t then (1 : ℕ) else 0) = T.card := by
    rw [← Finset.sum_filter]
    simp [T]
  have hsum : a = ∑ t ∈ T, c t := by
    simpa only [T, Finset.sum_filter] using hs
  rw [hT]
  by_contra h
  have hcard : T.card ≤ 1 := by omega
  by_cases h0 : T.card = 0
  · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hsum
    exact ha hsum
  · have h1 : T.card = 1 := by omega
    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp h1
    have hp : P t := (Finset.mem_filter.mp (show t ∈ T by simp [ht])).2
    have hc : c t = a := by simpa [ht] using hsum.symm
    have hle : (1 : ℕ) ≤ ∑ u, if P u ∧ c u = a then 1 else 0 := by
      simpa [hp, hc] using
        (Finset.single_le_sum (f := fun u => if P u ∧ c u = a then (1 : ℕ) else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))
    omega

private def residue (m : ℕ) (i : Fin (m - 1)) : ZMod m := (i.val + 1 : ℕ)

private theorem residue_injective (m : ℕ) : Function.Injective (residue m) := by
  intro a b hab
  have ha : a.val + 1 < m := by have := a.isLt; omega
  have hb : b.val + 1 < m := by have := b.isLt; omega
  apply Fin.ext
  have hval := congrArg ZMod.val hab
  change (((a.val + 1 : ℕ) : ZMod m).val) = (((b.val + 1 : ℕ) : ZMod m).val) at hval
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
  omega

private theorem residue_ne_zero (m : ℕ) (hm : 2 ≤ m) (a : Fin (m - 1)) : residue m a ≠ 0 := by
  intro h
  let _ : NeZero m := ⟨by omega⟩
  have ha : a.val + 1 < m := by have := a.isLt; omega
  have hval := congrArg ZMod.val h
  change (((a.val + 1 : ℕ) : ZMod m).val) = (0 : ZMod m).val at hval
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha, ZMod.val_zero] at hval
  omega

/-- The full lower bound, including the matrix witness and permutation counting. -/
theorem lowerBound_proved (m : ℕ) (hm : 2 ≤ m) : LowerBound m := by
  classical
  intro n hn
  cases n with
  | zero => omega
  | succ k =>
    refine ⟨lowerWitness m k, lowerWitness_semimagic m k, ?_⟩
    intro r hrep
    obtain ⟨p, c, hp⟩ := hrep
    let cnt (a : Fin (m - 1)) := ∑ t, if c t = residue m a then (1 : ℕ) else 0
    have ht : (∑ a, cnt a) ≤ r := by
      dsimp [cnt]
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ _ : Fin r, (1 : ℕ) :=
          Finset.sum_le_sum fun t _ => one_hit _ (residue_injective m) (c t)
        _ = r := by simp
    have hrow (a : Fin (m - 1)) : 2 * k ≤ r + cnt a := by
      let i : Fin k := a.castLE (by omega)
      have hi : i.val = a.val := rfl
      let H (j : Fin k) := ∑ t, if p t i.castSucc = j.castSucc then (1 : ℕ) else 0
      let G (j : Fin k) := ∑ t, if p t i.castSucc = j.castSucc ∧ c t = residue m a then (1 : ℕ) else 0
      have hcell (j : Fin k) : 2 ≤ H j + G j := by
        apply cell_hits (residue m a) (residue_ne_zero m hm a) c
          (fun t => p t i.castSucc = j.castSucc)
        simpa only [lowerWitness_entry, hi, residue, mul_ite, mul_one, mul_zero]
          using hp i.castSucc j.castSucc
      have hH : (∑ j, H j) ≤ r := by
        dsimp [H]
        rw [Finset.sum_comm]
        calc
          _ ≤ ∑ _ : Fin r, (1 : ℕ) :=
            Finset.sum_le_sum fun t _ => one_hit _ (Fin.castSucc_injective k) (p t i.castSucc)
          _ = r := by simp
      have hG : (∑ j, G j) ≤ cnt a := by
        dsimp [G, cnt]
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro t _
        by_cases h : c t = residue m a
        · simpa only [h, and_true, ite_true] using one_hit _ (Fin.castSucc_injective k) (p t i.castSucc)
        · simp [h]
      have hs : (∑ _ : Fin k, (2 : ℕ)) ≤ ∑ j, (H j + G j) :=
        Finset.sum_le_sum fun j _ => hcell j
      calc
        2 * k = ∑ _ : Fin k, (2 : ℕ) := by simp [Nat.mul_comm]
        _ ≤ ∑ j, (H j + G j) := hs
        _ = (∑ j, H j) + ∑ j, G j := Finset.sum_add_distrib
        _ ≤ r + cnt a := Nat.add_le_add hH hG
    calc
      2 * (m - 1) * (k + 1 - 1) = ∑ _ : Fin (m - 1), 2 * k := by simp; ring
      _ ≤ ∑ a, (r + cnt a) := Finset.sum_le_sum fun a _ => hrow a
      _ ≤ (m - 1) * r + r := by
        rw [Finset.sum_add_distrib]
        simpa using Nat.add_le_add_left ht ((m - 1) * r)
      _ = m * r := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ m)]

/-- The remaining hypothesis is the combinatorial upper bound. -/
theorem tendsto_B_div_of_upperBound (m : ℕ) (hm : 2 ≤ m) (hu : UpperBound m) :
    Tendsto (fun n : ℕ => (B m n : ℝ) / (n : ℝ)) atTop
      (𝓝 (2 - 2 / (m : ℝ))) :=
  tendsto_B_div_of_bounds m hm (lowerBound_proved m hm) hu

#print axioms lowerBound_proved
#print axioms tendsto_B_div_of_upperBound

#print axioms tendsto_B_div_of_bounds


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

#print axioms regular_decomposition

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

#print axioms transport


/-- Lift a semimagic matrix with bounded residue sums and remove the deficits
by adding multiples of the modulus. This is the modular repair step. -/
theorem bounded_residue_lift {m n D : ℕ} [NeZero m] (A : Square m n) (hA : SemiMagic A)
    (hr : ∀ i, (∑ j, (A i j).val) ≤ D) (hc : ∀ j, (∑ i, (A i j).val) ≤ D) :
    ∃ k ≤ (m - 1) + m * D, Representable A k := by
  obtain ⟨d, hAr, hAc⟩ := hA
  let R (i j : Fin n) := (A i j).val
  let K := d.val + m * D
  let r (i : Fin n) := D - (∑ j, R i j) / m
  let c (j : Fin n) := D - (∑ i, R i j) / m
  have fill (s : ℕ) (hs : s ≤ D) (he : (s : ZMod m) = d) :
      s + m * (D - s / m) = K := by
    have hd : s % m = d.val := by rw [← ZMod.val_natCast, he]
    have hdiv : s / m ≤ D := (Nat.div_le_self s m).trans hs
    have h := Nat.mod_add_div s m
    rw [hd] at h
    dsimp [K]
    rw [Nat.mul_sub_left_distrib]
    have hle : m * (s / m) ≤ m * D := Nat.mul_le_mul_left m hdiv
    omega
  have hRr (i : Fin n) : (∑ j, R i j) + m * r i = K := by
    apply fill _ (hr i)
    push_cast
    simpa [R] using hAr i
  have hRc (j : Fin n) : (∑ i, R i j) + m * c j = K := by
    apply fill _ (hc j)
    push_cast
    simpa [R] using hAc j
  have hrt : (∑ i, ∑ j, R i j) + m * (∑ i, r i) = n * K := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    simp [hRr]
  have hct : (∑ i, ∑ j, R i j) + m * (∑ j, c j) = n * K := by
    rw [Finset.sum_comm (f := R), Finset.mul_sum, ← Finset.sum_add_distrib]
    simp [hRc]
  have heq : (∑ i, r i) = ∑ j, c j := by
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hh : m * (∑ i, r i) = m * (∑ j, c j) := by omega
    exact Nat.eq_of_mul_eq_mul_left hm hh
  obtain ⟨Z, hZr, hZc⟩ := transport r c heq
  let W (i j : Fin n) := R i j + m * Z i j
  have hWr (i : Fin n) : ∑ j, W i j = K := by
    simp only [W, Finset.sum_add_distrib, ← Finset.mul_sum, hZr]
    exact hRr i
  have hWc (j : Fin n) : ∑ i, W i j = K := by
    simp only [W, Finset.sum_add_distrib, ← Finset.mul_sum, hZc]
    exact hRc j
  obtain ⟨p, hp⟩ := regular_decomposition W hWr hWc
  refine ⟨K, ?_, p, fun _ => 1, ?_⟩
  · have hlt := ZMod.val_lt d
    dsimp [K]
    omega
  · intro i j
    have hcast := congrArg (fun x : ℕ => (x : ZMod m)) (hp i j)
    simpa [W, R, Nat.cast_ite] using hcast

#print axioms bounded_residue_lift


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

#print axioms regular_completion


/-- The set defining B is nonempty for every positive modulus and every size. -/
theorem B_isLeast (m n : ℕ) (hm : 0 < m) : IsLeast {k | UniformBound m n k} (B m n) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let D := n * (m - 1)
  have h : UniformBound m n ((m - 1) + m * D) := by
    intro A hA
    have hr (i : Fin n) : (∑ j, (A i j).val) ≤ D := by
      calc
        _ ≤ ∑ _ : Fin n, (m - 1) := Finset.sum_le_sum fun j _ => by
          have ht := ZMod.val_lt (A i j)
          omega
        _ = D := by simp [D]
    have hc (j : Fin n) : (∑ i, (A i j).val) ≤ D := by
      calc
        _ ≤ ∑ _ : Fin n, (m - 1) := Finset.sum_le_sum fun i _ => by
          have ht := ZMod.val_lt (A i j)
          omega
        _ = D := by simp [D]
    exact bounded_residue_lift A hA hr hc
  exact ⟨Nat.sInf_mem ⟨_, h⟩, fun _ hk => Nat.sInf_le hk⟩

#print axioms B_isLeast


private theorem finite_regular_cover {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (W : V → V → ℕ)
    (hr : ∀ i, (∑ j, W i j) ≤ k) (hc : ∀ j, (∑ i, W i j) ≤ k) :
    ∃ p : Fin k → Equiv.Perm V, ∀ i j, W i j ≤ ∑ t, if p t i = j then 1 else 0 := by
  classical
  let e := Fintype.equivFin V
  let A (i j : Fin (Fintype.card V)) := W (e.symm i) (e.symm j)
  have hAr (i : Fin (Fintype.card V)) : (∑ j, A i j) ≤ k := by
    change (∑ j, W (e.symm i) (e.symm j)) ≤ k
    rw [e.symm.sum_comp (W (e.symm i))]
    exact hr (e.symm i)
  have hAc (j : Fin (Fintype.card V)) : (∑ i, A i j) ≤ k := by
    change (∑ i, W (e.symm i) (e.symm j)) ≤ k
    rw [e.symm.sum_comp (fun i => W i (e.symm j))]
    exact hc (e.symm j)
  obtain ⟨Z, _, _, hZr, hZc⟩ := regular_completion A hAr hAc
  obtain ⟨p, hp⟩ := regular_decomposition (fun i j => A i j + Z i j) hZr hZc
  refine ⟨fun t => (e.trans (p t)).trans e.symm, fun i j => ?_⟩
  have H : A (e i) (e j) ≤ ∑ t, if p t (e i) = e j then 1 else 0 :=
    (Nat.le_add_right _ _).trans_eq (hp (e i) (e j))
  simpa only [A, Equiv.symm_apply_apply, Equiv.trans_apply, Equiv.symm_apply_eq] using H

private theorem count_subtype {E : Type*} [Fintype E] (P : E → Prop) [DecidablePred P] :
    Fintype.card {e // P e} = ∑ e, if P e then (1 : ℕ) else 0 := by
  rw [Fintype.card_subtype, ← Finset.sum_filter]
  simp

private theorem paint_clones {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V] {k : ℕ}
    (l r : E → V)
    (hl : ∀ v, Fintype.card {e // l e = v} ≤ k)
    (hr : ∀ v, Fintype.card {e // r e = v} ≤ k) :
    ∃ color : E → Fin k,
      (∀ e f, l e = l f → color e = color f → e = f) ∧
      (∀ e f, r e = r f → color e = color f → e = f) := by
  classical
  let W (i j : V) := Fintype.card {e // l e = i ∧ r e = j}
  have hleft (i : V) : (∑ j, W i j) ≤ k := by
    simp only [W, count_subtype]
    rw [Finset.sum_comm]
    have eq (e : E) : (∑ j, if l e = i ∧ r e = j then (1 : ℕ) else 0) =
        if l e = i then 1 else 0 := by
      by_cases h : l e = i <;> simp [h]
    simp_rw [eq]
    rw [← count_subtype]
    exact hl i
  have hright (j : V) : (∑ i, W i j) ≤ k := by
    simp only [W, count_subtype]
    rw [Finset.sum_comm]
    have eq (e : E) : (∑ i, if l e = i ∧ r e = j then (1 : ℕ) else 0) =
        if r e = j then 1 else 0 := by
      by_cases h : r e = j <;> simp [h]
    simp_rw [eq]
    rw [← count_subtype]
    exact hr j
  obtain ⟨p, hp⟩ := finite_regular_cover W hleft hright
  let embed (i j : V) : {e // l e = i ∧ r e = j} ↪ {t : Fin k // p t i = j} :=
    (Fintype.equivFin _).toEmbedding.trans <|
      (Fin.castLEEmb (by rw [count_subtype (fun t : Fin k => p t i = j)]; exact hp i j)).trans (Fintype.equivFin _).symm.toEmbedding
  let C (e : E) : Fin k := (embed (l e) (r e) ⟨e, rfl, rfl⟩).val
  have hC (e : E) : p (C e) (l e) = r e := (embed (l e) (r e) ⟨e, rfl, rfl⟩).property
  have cAt (e : E) (i j : V) (hi : l e = i) (hj : r e = j) :
      (embed i j ⟨e, hi, hj⟩).val = C e := by
    subst i
    subst j
    rfl
  have same (e f : E) (he : l e = l f) (hf : r e = r f) (h : C e = C f) : e = f := by
    have h' : C e = (embed (l e) (r e) ⟨f, he.symm, hf.symm⟩).val := by
      exact h.trans (cAt f (l e) (r e) he.symm hf.symm).symm
    exact congrArg Subtype.val ((embed (l e) (r e)).injective (Subtype.ext h'))
  refine ⟨C, ?_, ?_⟩
  · intro e f he h
    apply same e f he _ h
    rw [← hC e, ← hC f, he, h]
  · intro e f hf h
    apply same e f _ hf h
    apply (p (C e)).injective
    rw [hC e, h, hC f, hf]

#print axioms paint_clones


private theorem block_bounds {d k : ℕ} (hk : 0 < k) (color : Fin d → Fin k)
    (h : ∀ x y, x.val / k = y.val / k → color x = color y → x = y) (a : Fin k) :
    d / k ≤ Fintype.card {x // color x = a} ∧
    Fintype.card {x // color x = a} ≤ d / k + (if d % k = 0 then 0 else 1) := by
  classical
  constructor
  · let slot (b : Fin (d / k)) (t : Fin k) : Fin d :=
      ⟨t.val + b.val * k, calc
        _ < (b.val + 1) * k := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (b.val * k)]; omega
        _ ≤ (d / k) * k := Nat.mul_le_mul_right k b.isLt
        _ ≤ d := Nat.div_mul_le_self d k⟩
    have block (b : Fin (d / k)) (t : Fin k) : (slot b t).val / k = b.val := by
      change (t.val + b.val * k) / k = b.val
      rw [Nat.mul_comm b.val k, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt t.isLt, zero_add]
    have hi (b : Fin (d / k)) : Function.Injective (fun t => color (slot b t)) := by
      intro x y he
      have ee := congrArg Fin.val (h (slot b x) (slot b y) ((block b x).trans (block b y).symm) he)
      apply Fin.ext
      change x.val + b.val * k = y.val + b.val * k at ee
      omega
    let chooseSlot (b : Fin (d / k)) : Fin k := Classical.choose (Finite.injective_iff_surjective.mp (hi b) a)
    have hchoose (b : Fin (d / k)) : color (slot b (chooseSlot b)) = a :=
      Classical.choose_spec (Finite.injective_iff_surjective.mp (hi b) a)
    let into (b : Fin (d / k)) : {x // color x = a} := ⟨slot b (chooseSlot b), hchoose b⟩
    have hinj : Function.Injective into := by
      intro b c hh
      apply Fin.ext
      have hb := congrArg (fun x : {x // color x = a} => x.val.val / k) hh
      change (slot b (chooseSlot b)).val / k = (slot c (chooseSlot c)).val / k at hb
      simpa only [block] using hb
    simpa using Fintype.card_le_of_injective into hinj
  · let into (x : {x // color x = a}) : Fin (d / k + (if d % k = 0 then 0 else 1)) :=
      ⟨x.val.val / k, by
        by_cases hzero : d % k = 0
        · simp only [hzero, ite_true, Nat.add_zero]
          apply (Nat.div_lt_iff_lt_mul hk).2
          have hd := Nat.mod_add_div d k
          rw [hzero, Nat.zero_add] at hd
          rw [Nat.mul_comm (d / k), hd]
          exact x.val.isLt
        · simpa only [hzero, ite_false] using Nat.lt_succ_of_le (Nat.div_le_div_right (c := k) x.val.isLt.le)⟩
    have hinj : Function.Injective into := by
      intro x y he
      apply Subtype.ext
      exact h x.val y.val (congrArg Fin.val he) (x.property.trans y.property.symm)
    simpa using Fintype.card_le_of_injective into hinj

private noncomputable def endpointRank {E : Type*} [Fintype E] {n : ℕ} (v : E → Fin n) (e : E) : ℕ :=
  ((Fintype.equivFin {x // v x = v e}) ⟨e, rfl⟩).val

private theorem rank_at {E : Type*} [Fintype E] {n : ℕ} (v : E → Fin n) (i : Fin n)
    (e : {x // v x = i}) :
    endpointRank v e.val = ((Fintype.equivFin {x // v x = i}) e).val := by
  obtain ⟨e, he⟩ := e
  subst i
  rfl

private theorem split_endpoint {E : Type*} [Fintype E] {n k : ℕ} (hk : 0 < k)
    (v : E → Fin n) (hd : ∀ i, Fintype.card {e // v e = i} ≤ n) :
    ∃ l : E → Fin n × Fin n,
      (∀ x, Fintype.card {e // l e = x} ≤ k) ∧
      ∀ (color : E → Fin k), (∀ e f, l e = l f → color e = color f → e = f) →
        ∀ i a, let d := Fintype.card {e // v e = i}
          d / k ≤ Fintype.card {e // v e = i ∧ color e = a} ∧
          Fintype.card {e // v e = i ∧ color e = a} ≤ d / k + (if d % k = 0 then 0 else 1) := by
  classical
  have ranklt (e : E) : endpointRank v e < n :=
    (Fin.isLt ((Fintype.equivFin {x // v x = v e}) ⟨e, rfl⟩)).trans_le (hd (v e))
  let l (e : E) : Fin n × Fin n :=
    (v e, ⟨endpointRank v e / k, (Nat.div_le_self _ _).trans_lt (ranklt e)⟩)
  refine ⟨l, ?_, ?_⟩
  · intro x
    let f (e : {e // l e = x}) : Fin k := ⟨endpointRank v e.val % k, Nat.mod_lt _ hk⟩
    have hin : Function.Injective f := by
      intro e g h
      have hl : l e.val = l g.val := e.property.trans g.property.symm
      have hv : v e.val = v g.val := congrArg Prod.fst hl
      have hq : endpointRank v e.val / k = endpointRank v g.val / k :=
        congrArg (fun p : Fin n × Fin n => p.2.val) hl
      have hm : endpointRank v e.val % k = endpointRank v g.val % k := congrArg Fin.val h
      have heq : endpointRank v e.val = endpointRank v g.val := by
        rw [← Nat.mod_add_div (endpointRank v e.val) k, ← Nat.mod_add_div (endpointRank v g.val) k, hq, hm]
      apply Subtype.ext
      have fRank := (Fintype.equivFin {z // v z = v g.val}).injective
        (show (Fintype.equivFin _) ⟨e.val, hv⟩ = (Fintype.equivFin _) ⟨g.val, rfl⟩ by
          apply Fin.ext
          rw [← rank_at v (v g.val) ⟨e.val, hv⟩, ← rank_at v (v g.val) ⟨g.val, rfl⟩]
          exact heq)
      exact congrArg (fun z : {z : E // v z = v g.val} => z.val) fRank
    simpa using Fintype.card_le_of_injective f hin
  · intro color hcolor i a
    let e := Fintype.equivFin {x // v x = i}
    let C (x : Fin (Fintype.card {x // v x = i})) := color (e.symm x).val
    have hin x y (hq : x.val / k = y.val / k) (hh : C x = C y) : x = y := by
      have hl : l (e.symm x).val = l (e.symm y).val := by
        apply Prod.ext
        · exact (e.symm x).property.trans (e.symm y).property.symm
        · apply Fin.ext
          change endpointRank v (e.symm x).val / k = endpointRank v (e.symm y).val / k
          rw [rank_at v i (e.symm x), rank_at v i (e.symm y)]
          change ((e (e.symm x)).val / k) = ((e (e.symm y)).val / k)
          simpa only [e.apply_symm_apply] using hq
      exact e.symm.injective (Subtype.ext (hcolor _ _ hl hh))
    have equiv : {x // C x = a} ≃ {x // v x = i ∧ color x = a} :=
      { toFun := fun x => ⟨(e.symm x.val).val, (e.symm x.val).property, x.property⟩
        invFun := fun x => ⟨e ⟨x.val, x.property.1⟩, by simp [C, x.property.2]⟩
        left_inv := fun x => Subtype.ext (e.apply_symm_apply x.val)
        right_inv := fun x => Subtype.ext (congrArg (fun z : {x : E // v x = i} => z.val)
          (e.symm_apply_apply ⟨x.val, x.property.1⟩)) }
    rw [← Fintype.card_congr equiv]
    exact block_bounds hk C hin a

#print axioms split_endpoint


private theorem paint_mask {n m : ℕ} (hm : 0 < m)
    (M : Fin n → Fin n → Prop) [∀ i j, Decidable (M i j)] :
    ∃ C : Fin n → Fin n → Fin m,
      (∀ i a, let d := Fintype.card {j // M i j}
        d / m ≤ Fintype.card {j // M i j ∧ C i j = a} ∧
        Fintype.card {j // M i j ∧ C i j = a} ≤ d / m + (if d % m = 0 then 0 else 1)) ∧
      (∀ j a, let d := Fintype.card {i // M i j}
        d / m ≤ Fintype.card {i // M i j ∧ C i j = a} ∧
        Fintype.card {i // M i j ∧ C i j = a} ≤ d / m + (if d % m = 0 then 0 else 1)) := by
  classical
  let E := {x : Fin n × Fin n // M x.1 x.2}
  let L (e : E) := e.val.1
  let R (e : E) := e.val.2
  let row (i : Fin n) : {e // L e = i} ≃ {j // M i j} :=
    { toFun := fun e => ⟨R e.val, by
        have h : M (L e.val) (R e.val) := e.val.property
        rwa [e.property] at h⟩
      invFun := fun j => ⟨⟨(i, j.val), j.property⟩, rfl⟩
      left_inv := fun ⟨⟨⟨i', j⟩, h⟩, he⟩ => by cases he; rfl
      right_inv := fun _ => rfl }
  let col (j : Fin n) : {e // R e = j} ≃ {i // M i j} :=
    { toFun := fun e => ⟨L e.val, by
        have h : M (L e.val) (R e.val) := e.val.property
        rwa [e.property] at h⟩
      invFun := fun i => ⟨⟨(i.val, j), i.property⟩, rfl⟩
      left_inv := fun ⟨⟨⟨i, j'⟩, h⟩, he⟩ => by cases he; rfl
      right_inv := fun _ => rfl }
  have hL (i : Fin n) : Fintype.card {e // L e = i} ≤ n := by
    rw [Fintype.card_congr (row i)]
    simpa using Fintype.card_le_of_injective (fun j : {j // M i j} => j.val) Subtype.val_injective
  have hR (j : Fin n) : Fintype.card {e // R e = j} ≤ n := by
    rw [Fintype.card_congr (col j)]
    simpa using Fintype.card_le_of_injective (fun i : {i // M i j} => i.val) Subtype.val_injective
  obtain ⟨l, hl, bl⟩ := split_endpoint hm L hL
  obtain ⟨r, hr, br⟩ := split_endpoint hm R hR
  obtain ⟨color, cl, cr⟩ := paint_clones l r hl hr
  let C (i j : Fin n) : Fin m := if h : M i j then color ⟨(i, j), h⟩ else ⟨0, hm⟩
  have hC (i j : Fin n) (h : M i j) : C i j = color ⟨(i, j), h⟩ := by simp [C, h]
  refine ⟨C, ?_, ?_⟩
  · intro i a
    let e : {x : E // L x = i ∧ color x = a} ≃ {j // M i j ∧ C i j = a} :=
      { toFun := fun ⟨⟨⟨i',j⟩,h⟩,he,hcolor⟩ => by
          change i' = i at he
          subst i'
          exact ⟨j, h, (hC i j h).trans hcolor⟩
        invFun := fun j => ⟨⟨(i, j.val), j.property.1⟩, rfl,
          (hC i j.val j.property.1).symm.trans j.property.2⟩
        left_inv := fun ⟨⟨⟨i',j⟩,h⟩,he,_⟩ => by change i' = i at he; subst i'; rfl
        right_inv := fun ⟨j,_,_⟩ => rfl }
    simpa only [Fintype.card_congr (row i), Fintype.card_congr e] using bl color cl i a
  · intro j a
    let e : {x : E // R x = j ∧ color x = a} ≃ {i // M i j ∧ C i j = a} :=
      { toFun := fun ⟨⟨⟨i,j'⟩,h⟩,he,hcolor⟩ => by
          change j' = j at he
          subst j'
          exact ⟨i, h, (hC i j h).trans hcolor⟩
        invFun := fun i => ⟨⟨(i.val,j), i.property.1⟩, rfl,
          (hC i.val j i.property.1).symm.trans i.property.2⟩
        left_inv := fun ⟨⟨⟨i,j'⟩,h⟩,he,_⟩ => by change j' = j at he; subst j'; rfl
        right_inv := fun ⟨i,_,_⟩ => rfl }
    simpa only [Fintype.card_congr (col j), Fintype.card_congr e] using br color cr j a

#print axioms paint_mask


private theorem line_counts {n m : ℕ} [NeZero m] (v : Fin n → ZMod m)
    (C : ZMod m → Fin n → ZMod m)
    (hC : ∀ s a, let d := Fintype.card {j // v j = s}
      d / m ≤ Fintype.card {j // v j = s ∧ C s j = a} ∧
      Fintype.card {j // v j = s ∧ C s j = a} ≤ d / m + (if d % m = 0 then 0 else 1)) (a : ZMod m) :
    let W (j : Fin n) := (if C (v j) j = a then 1 else 0) +
      (if v j - C (v j) j = a then 1 else 0)
    2 * (n / m) - 2 * (m - 1) ≤ ∑ j, W j ∧
    (∑ j, W j) ≤ 2 * (n / m) + 2 * m := by
  classical
  dsimp only
  let d (s : ZMod m) := Fintype.card {j // v j = s}
  let Q : ℕ := ∑ s, d s / m
  let R : ℕ := ∑ s, d s % m
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hsum : (∑ s, d s) = n := by
    simp only [d, count_subtype]
    rw [Finset.sum_comm]
    simp
  have hdecomp : R + m * Q = n := by
    dsimp only [R, Q]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← hsum]
    exact Finset.sum_congr rfl fun s _ => Nat.mod_add_div (d s) m
  have hR : R ≤ m * (m - 1) := by
    calc
      _ ≤ ∑ _ : ZMod m, (m - 1) := Finset.sum_le_sum fun s _ => by
        have hh := Nat.mod_lt (d s) hm
        omega
      _ = _ := by simp [ZMod.card]
  have hQlo : Q ≤ n / m := by
    have hh : m * Q ≤ n := by omega
    simpa only [Nat.mul_div_cancel_left Q hm] using (Nat.div_le_div_right (c := m) hh)
  have hQhi : n / m ≤ Q + (m - 1) := by
    have hh : n ≤ m * (Q + (m - 1)) := by rw [Nat.mul_add]; omega
    simpa only [Nat.mul_div_cancel_left (Q + (m - 1)) hm] using (Nat.div_le_div_right (c := m) hh)
  have count (g : ZMod m → ZMod m) :
      Q ≤ (∑ j, if C (v j) j = g (v j) then (1 : ℕ) else 0) ∧
      (∑ j, if C (v j) j = g (v j) then (1 : ℕ) else 0) ≤ Q + m := by
    have hpart : (∑ j, if C (v j) j = g (v j) then (1 : ℕ) else 0) =
        ∑ s, Fintype.card {j // v j = s ∧ C s j = g s} := by
      simp only [count_subtype]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simp only [ite_and]
      simp
    rw [hpart]
    constructor
    · exact Finset.sum_le_sum fun s _ => (hC s (g s)).1
    · calc
        _ ≤ ∑ s, (d s / m + 1) := Finset.sum_le_sum fun s _ =>
          (hC s (g s)).2.trans (Nat.add_le_add_left (by split <;> omega) _)
        _ = Q + m := by simp [Q, Finset.sum_add_distrib, ZMod.card]
  have h1 := count (fun _ => a)
  have h2 := count (fun s => s - a)
  have he (j : Fin n) : (v j - C (v j) j = a) ↔ C (v j) j = v j - a := by
    constructor <;> intro hh <;> simpa only [sub_sub_cancel] using congrArg (fun x => v j - x) hh
  simp only [Finset.sum_add_distrib, he]
  constructor <;> omega

private theorem balanced_pieces {m n : ℕ} [NeZero m] (A : Square m n) :
    ∃ W : ZMod m → Fin n → Fin n → ℕ,
      (∀ i j, A i j = ∑ a ∈ Finset.univ.erase (0 : ZMod m), a * (W a i j : ZMod m)) ∧
      (∀ a i, 2 * (n / m) - 2 * (m - 1) ≤ ∑ j, W a i j ∧
        (∑ j, W a i j) ≤ 2 * (n / m) + 2 * m) ∧
      (∀ a j, 2 * (n / m) - 2 * (m - 1) ≤ ∑ i, W a i j ∧
        (∑ i, W a i j) ≤ 2 * (n / m) + 2 * m) := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  choose paint hrow hcol using fun s : ZMod m => paint_mask hm (fun i j => A i j = s)
  let e := (ZMod.finEquiv m).toEquiv
  let C (s : ZMod m) (i j : Fin n) := e (paint s i j)
  have he (s : ZMod m) (i j : Fin n) (a : ZMod m) :
      C s i j = a ↔ paint s i j = e.symm a := by
    change e (paint s i j) = a ↔ _
    exact e.eq_symm_apply.symm
  let W (a : ZMod m) (i j : Fin n) := (if C (A i j) i j = a then (1 : ℕ) else 0) +
    (if A i j - C (A i j) i j = a then 1 else 0)
  refine ⟨W, ?_, ?_, ?_⟩
  · intro i j
    have pick (v : ZMod m) : (∑ a ∈ Finset.univ.erase (0 : ZMod m),
        a * (if v = a then 1 else 0)) = v := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_erase, Finset.mem_univ, and_true]
      by_cases h : v = 0 <;> simp [h]
    simp only [W, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_add, Finset.sum_add_distrib, pick]
    abel
  · intro a i
    exact line_counts (A i) (fun s j => C s i j) (fun s b => by
      simpa only [count_subtype, he] using hrow s i (e.symm b)) a
  · intro a j
    exact line_counts (fun i => A i j) (fun s i => C s i j) (fun s b => by
      simpa only [count_subtype, he] using hcol s j (e.symm b)) a

#print axioms balanced_pieces


private theorem rep_add {m n r s : ℕ} {A E : Square m n}
    (hA : Representable A r) (hE : Representable E s) :
    Representable (fun i j => A i j + E i j) (r + s) := by
  obtain ⟨p, c, hp⟩ := hA
  obtain ⟨q, d, hq⟩ := hE
  refine ⟨Fin.addCases p q, Fin.addCases c d, fun i j => ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, hp, hq]

private theorem rep_scale {m n r : ℕ} {A : Square m n} (b : ZMod m)
    (hA : Representable A r) : Representable (fun i j => b * A i j) r := by
  obtain ⟨p, c, hp⟩ := hA
  refine ⟨p, fun t => b * c t, fun i j => ?_⟩
  change b * A i j = _
  rw [hp, Finset.mul_sum]
  simp only [mul_assoc]

private theorem rep_sum {ι : Type*} {m n : ℕ} (s : Finset ι)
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

private theorem rep_semimagic {m n r : ℕ} {A : Square m n} (h : Representable A r) : SemiMagic A := by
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

private theorem semimagic_sub {m n : ℕ} {A E : Square m n}
    (hA : SemiMagic A) (hE : SemiMagic E) : SemiMagic (fun i j => A i j - E i j) := by
  obtain ⟨a, ha, ha'⟩ := hA
  obtain ⟨e, he, he'⟩ := hE
  exact ⟨a-e, fun i => by rw [Finset.sum_sub_distrib, ha, he],
    fun j => by rw [Finset.sum_sub_distrib, ha', he']⟩

private theorem rep_regular {m n p : ℕ} (b : ZMod m) (W : Fin n → Fin n → ℕ)
    (hr : ∀ i, ∑ j, W i j = p) (hc : ∀ j, ∑ i, W i j = p) :
    Representable (fun i j => b * (W i j : ZMod m)) p := by
  apply rep_scale
  obtain ⟨f, hf⟩ := regular_decomposition W hr hc
  refine ⟨f, fun _ => 1, fun i j => ?_⟩
  have H := congrArg (fun x : ℕ => (x : ZMod m)) (hf i j)
  simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, one_mul] using H

private theorem residue_sum_le {ι : Type*} {m : ℕ} [NeZero m] (s : Finset ι)
    (F : ι → ZMod m) : (∑ a ∈ s, F a).val ≤ ∑ a ∈ s, (F a).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    calc
      _ ≤ (F a).val + (∑ b ∈ s, F b).val := by rw [ZMod.val_add]; exact Nat.mod_le _ _
      _ ≤ _ := Nat.add_le_add_left ih _

private theorem residue_weight_le {m : ℕ} [NeZero m] (a : ZMod m) (z : ℕ) :
    (a * (z : ZMod m)).val ≤ (m - 1) * z := by
  cases z with
  | zero => simp
  | succ z =>
    have hh := ZMod.val_lt (a * (z.succ : ZMod m))
    have hlo : (a * (z.succ : ZMod m)).val ≤ m - 1 := by omega
    exact hlo.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (m - 1) (Nat.succ_le_succ (Nat.zero_le z)))

#print axioms residue_sum_le


/-- Every fixed modulus admits an upper bound with the optimal leading term. -/
theorem upperBound_proved (m : ℕ) (hm : 2 ≤ m) : UpperBound m := by
  classical
  let _ : NeZero m := ⟨by omega⟩
  refine ⟨10 * m ^ 5, ?_⟩
  intro n hn A hA
  obtain ⟨W, hW, hWr, hWc⟩ := balanced_pieces A
  let U := Finset.univ.erase (0 : ZMod m)
  let p := 2 * (n / m) + 2 * m
  let D := 4 * m * (m - 1)^2
  have hU : U.card = m - 1 := by simp [U, ZMod.card]
  choose Z hZr hZc hPr hPc using fun a : ZMod m =>
    regular_completion (k := p) (W a) (fun i => (hWr a i).2) (fun j => (hWc a j).2)
  have hZlo (a : ZMod m) (i : Fin n) : (∑ j, Z a i j) ≤ 4 * m := by
    have hh := (hWr a i).1
    rw [hZr]
    dsimp [p]
    omega
  have hZhi (a : ZMod m) (j : Fin n) : (∑ i, Z a i j) ≤ 4 * m := by
    have hh := (hWc a j).1
    rw [hZc]
    dsimp [p]
    omega
  let T (a : ZMod m) (i j : Fin n) := a * ((W a i j + Z a i j : ℕ) : ZMod m)
  let S (i j : Fin n) := ∑ a ∈ U, T a i j
  have hSrep : Representable S ((m - 1) * p) := by
    have hh := rep_sum U T (fun _ => p) (fun a _ =>
      rep_regular a (fun i j => W a i j + Z a i j) (hPr a) (hPc a))
    have hlen : (∑ _ ∈ U, p) = (m - 1) * p := by
      rw [Finset.sum_const]
      change U.card * p = _
      rw [hU]
    rw [hlen] at hh
    exact hh
  have hS (i j : Fin n) : S i j = A i j + ∑ a ∈ U, a * (Z a i j : ZMod m) := by
    simp only [S, T, Nat.cast_add, mul_add, Finset.sum_add_distrib]
    rw [hW i j]
  let E (i j : Fin n) := A i j - S i j
  have hE (i j : Fin n) : E i j = ∑ a ∈ U, (-a) * (Z a i j : ZMod m) := by
    simp [E, hS, Finset.sum_neg_distrib, neg_mul]
  have hEs : SemiMagic E := semimagic_sub hA (rep_semimagic hSrep)
  have line (L : Fin n → ZMod m) (Y : ZMod m → Fin n → ℕ)
      (hL : ∀ i, L i = ∑ a ∈ U, (-a) * (Y a i : ZMod m))
      (hY : ∀ a, (∑ i, Y a i) ≤ 4 * m) : (∑ i, (L i).val) ≤ D := by
    calc
      _ ≤ ∑ i, ∑ a ∈ U, ((-a) * (Y a i : ZMod m)).val :=
        Finset.sum_le_sum fun i _ => by rw [hL]; exact residue_sum_le U _
      _ ≤ ∑ i, ∑ a ∈ U, (m - 1) * Y a i :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => residue_weight_le (-a) (Y a i)
      _ = ∑ a ∈ U, (m - 1) * (∑ i, Y a i) := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
      _ ≤ ∑ _ ∈ U, (m - 1) * (4 * m) :=
        Finset.sum_le_sum fun a _ => Nat.mul_le_mul_left _ (hY a)
      _ = D := by
        rw [Finset.sum_const]
        change U.card * ((m - 1) * (4 * m)) = D
        rw [hU]
        dsimp only [D]
        ring
  have hEr (i : Fin n) : (∑ j, (E i j).val) ≤ D :=
    line (E i) (fun a j => Z a i j) (hE i) (fun a => hZlo a i)
  have hEc (j : Fin n) : (∑ i, (E i j).val) ≤ D :=
    line (fun i => E i j) (fun a i => Z a i j) (fun i => hE i j) (fun a => hZhi a j)
  obtain ⟨r, hr, hrep⟩ := bounded_residue_lift E hEs hEr hEc
  refine ⟨(m - 1) * p + r, ?_, ?_⟩
  · have hsum : (fun i j => S i j + E i j) = A := by
      funext i j
      dsimp only [E]
      ring
    rw [← hsum]
    exact rep_add hSrep hrep
  · have hsub : m - 1 ≤ m := Nat.sub_le ..
    have hD : D ≤ 4 * m * m^2 := by
      dsimp only [D]
      gcongr
    have hq : m * (n / m) ≤ n := Nat.mul_div_le n m
    have hmono (a b : ℕ) (h : a ≤ b) : m ^ a ≤ m ^ b := by gcongr; omega
    have h2 : m^2 ≤ m^5 := hmono 2 5 (by decide)
    have h3 : m^3 ≤ m^5 := hmono 3 5 (by decide)
    calc
      _ ≤ m * ((m - 1) * p + ((m - 1) + m * D)) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hr _)
      _ = 2 * (m - 1) * (m * (n / m)) +
          (m * (2 * m * (m - 1)) + m * (m - 1) + m * (m * D)) := by dsimp only [p]; ring
      _ ≤ 2 * (m - 1) * n + (2 * m^3 + m^2 + 4*m^5) := by
        apply Nat.add_le_add (Nat.mul_le_mul_left _ hq)
        have hh : m * (2 * m * (m - 1)) + m * (m - 1) + m * (m * D) ≤
            m * (2 * m * m) + m * m + m * (m * (4 * m * m^2)) := by gcongr
        exact hh.trans_eq (by ring)
      _ ≤ 2 * (m - 1) * n + 10 * m^5 := by omega

theorem main (m : ℕ) (hm : 2 ≤ m) :
    Tendsto (fun n : ℕ => (B m n : ℝ) / (n : ℝ)) atTop (𝓝 (2 - 2 / (m : ℝ))) :=
  tendsto_B_div_of_upperBound m hm (upperBound_proved m hm)

#print axioms upperBound_proved
#print axioms main

end SemimagicAsymptotic
