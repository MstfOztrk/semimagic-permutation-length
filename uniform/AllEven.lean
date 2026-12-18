import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/- Lean 4.19.0, Mathlib v4.19.0. A parity obstruction for even moduli. -/
namespace EvenObstruction
open Finset
abbrev Square (m n : ℕ) := Fin n → Fin n → ZMod m
def SemiMagic {m n : ℕ} (A : Square m n) : Prop :=
  ∃ d : ZMod m, (∀ i, ∑ j, A i j = d) ∧ (∀ j, ∑ i, A i j = d)
def Representable {m n : ℕ} (A : Square m n) (r : ℕ) : Prop :=
  ∃ (p : Fin r → Equiv.Perm (Fin n)) (c : Fin r → ZMod m),
    ∀ i j, A i j = ∑ t, c t * (if p t i = j then 1 else 0)

variable {m n r h : ℕ}
def cnt (c : Fin r → ZMod m) (a : ZMod m) (s : Finset (Fin r)) : ℕ :=
  ∑ t ∈ s, if c t = a then 1 else 0

theorem cell (c : Fin r → ZMod m) (a : ZMod m) (ha : a ≠ 0)
    (s : Finset (Fin r)) (hs : ∑ t ∈ s, c t = a) :
    2 ≤ s.card + cnt c a s ∧
    (s.card + cnt c a s = 2 → ∀ y, y + y = a → 2 ∣ cnt c y s) := by
  have hp : s.card ≠ 0 := by
    intro he
    rw [card_eq_zero.mp he, sum_empty] at hs
    exact ha hs.symm
  by_cases h1 : s.card = 1
  · obtain ⟨t, rfl⟩ := card_eq_one.mp h1
    simp only [sum_singleton] at hs
    refine ⟨by unfold cnt; rw [sum_singleton]; simp [hs], fun _ y hy => ?_⟩
    have hne : c t ≠ y := by
      intro ht
      rw [← ht, hs] at hy
      exact ha (add_left_cancel (hy.trans (add_zero a).symm))
    unfold cnt; rw [sum_singleton]; simp [hne]
  refine ⟨by omega, fun he y hy => ?_⟩
  obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp (show s.card = 2 by omega)
  rw [sum_pair huv] at hs
  have iff' : c u = y ↔ c v = y := by
    constructor
    · intro H
      rw [H] at hs
      exact add_left_cancel (hs.trans hy.symm)
    · intro H
      rw [H] at hs
      exact add_right_cancel (hs.trans hy.symm)
  unfold cnt
  rw [sum_pair huv]
  simp only [iff']
  rw [← two_mul]; exact dvd_mul_right _ _

def hits (p : Fin r → Equiv.Perm (Fin n)) (i j : Fin n) :=
  univ.filter fun t => p t i = j

theorem row {A : Square m n} {p : Fin r → Equiv.Perm (Fin n)}
    {c : Fin r → ZMod m} (rep : ∀ i j, A i j = ∑ t, c t * (if p t i = j then 1 else 0))
    (i : Fin n) (a : ZMod m) (ha : a ≠ 0) (hi : ∀ j, A i j = a) :
    2*n ≤ r + cnt c a univ ∧
    (r + cnt c a univ = 2*n → ∀ y, y+y = a → 2 ∣ cnt c y univ) := by
  have hc (j) := cell c a ha (hits p i j) (by
    rw [← hi j, rep]
    simp [hits, sum_filter])
  let f := fun j => (hits p i j).card + cnt c a (hits p i j)
  have H : ∑ j, f j = r + cnt c a univ := by
    have hcard := sum_fiberwise univ (fun t => p t i) (fun _ => (1 : ℕ))
    simp only [sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_fin] at hcard
    unfold f cnt hits
    rw [sum_add_distrib, hcard, sum_fiberwise]
  have H2 : ∑ _ : Fin n, (2 : ℕ) = 2*n := by simp [mul_comm]
  have hl : ∀ j ∈ univ, 2 ≤ f j := fun j _ => (hc j).1
  refine ⟨?_, fun he y hy => ?_⟩
  · rw [← H2, ← H]
    exact sum_le_sum hl
  · unfold cnt
    rw [← sum_fiberwise univ (fun t => p t i)]
    apply dvd_sum
    intro j hj
    apply (hc j).2 _ y hy
    exact (hl j hj).antisymm' (by
      apply le_of_not_gt
      intro lt
      have bad := sum_lt_sum hl ⟨j,hj,lt⟩
      rw [H2,H,he] at bad
      exact lt_irrefl _ bad)

def ev (h j : ℕ) : ZMod (2*h) := ↑(2*j)
def pool (h : ℕ) := (Ico 1 h).image (ev h)
theorem ev_inj {i j : ℕ} (hi : i < h) (hj : j < h)
    (he : ev h i = ev h j) : i = j := by
  have H := congrArg ZMod.val he
  unfold ev at H
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at H
  omega

theorem pool_card (h : ℕ) : (pool h).card = h-1 := by
  unfold pool
  rw [card_image_of_injOn, Nat.card_Ico]
  intro i hi j hj he
  exact ev_inj (mem_Ico.mp hi).2 (mem_Ico.mp hj).2 he

def parity (h : ℕ) := ZMod.castHom (show 2 ∣ 2*h from dvd_mul_right _ _) (ZMod 2)
theorem pool_even {x : ZMod (2*h)} (hx : x ∈ pool h) : parity h x = 0 := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  unfold ev
  rw [map_natCast]
  exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_mul_right _ _)

theorem outside (c : Fin r → ZMod (2*h)) (s : Finset (Fin r)) :
    (∑ a ∈ pool h, cnt c a s) + (if parity h (∑ t ∈ s, c t) = 0 then 0 else 1) ≤ s.card := by
  have H : (∑ a ∈ pool h, cnt c a s) = (s.filter fun t => c t ∈ pool h).card := by
    unfold cnt
    rw [sum_comm, card_filter]
    apply sum_congr rfl
    intro t _
    simp
  rw [H]
  split
  · exact Nat.add_zero _ ▸ card_filter_le _ _
  · rename_i hne
    have hlt := card_le_card (filter_subset (fun t => c t ∈ pool h) s)
    by_contra! bad
    have he := eq_of_subset_of_card_le (filter_subset (fun t => c t ∈ pool h) s) (by omega)
    apply hne
    rw [map_sum]
    apply sum_eq_zero
    intro t ht
    have ht' : t ∈ s.filter (fun z => c z ∈ pool h) := by rw [he]; exact ht
    exact pool_even (mem_filter.mp ht').2

def special (h N : ℕ) : Fin (N+1) → ZMod (2*h) :=
  Fin.lastCases (-(N : ZMod (2*h))) (fun _ => 1)

theorem budget {N : ℕ} {A : Square (2*h) (N+1)}
    {p : Fin r → Equiv.Perm (Fin (N+1))} {c : Fin r → ZMod (2*h)}
    (rep : ∀ i j, A i j = ∑ t, c t * (if p t i = j then 1 else 0))
    (i : Fin (N+1)) (hi : ∀ j, A i j = special h N j) :
    (∑ a ∈ pool h, cnt c a univ) + N + (if 2 ∣ N then 0 else 1) ≤ r := by
  have hl := sum_le_sum (s := univ) (fun j _ => outside c (hits p i j))
  rw [sum_add_distrib, sum_comm] at hl
  have hcard := sum_fiberwise univ (fun t => p t i) (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_fin] at hcard
  have H (j) : ∑ t ∈ hits p i j, c t = special h N j := by
    rw [← hi j, rep]; simp [hits, sum_filter]
  simp only [H] at hl
  simp only [cnt, hits, sum_fiberwise, hcard] at hl
  rw [Fin.sum_univ_castSucc (f := fun j => if parity h (special h N j) = 0 then (0:ℕ) else 1)] at hl
  simp [special, ZMod.natCast_zmod_eq_zero_iff_dvd, ← add_assoc] at hl
  simpa [cnt] using hl

def base (h N : ℕ) (i : Fin N) : Fin (N+1) → ZMod (2*h) :=
  if i.val = 0 then special h N else fun _ => ev h i.val

def witness (h N : ℕ) : Square (2*h) (N+1) :=
  Fin.lastCases (fun j => -∑ i, base h N i j) (base h N)

theorem magic {N q : ℕ} (hn : N+1 = h*q) : SemiMagic (witness h N) := by
  have H (i : Fin N) : ∑ j, base h N i j = 0 := by
    unfold base
    split
    · simp [special, Fin.sum_univ_castSucc]
    · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hn]
      unfold ev
      rw [← Nat.cast_mul, ZMod.natCast_zmod_eq_zero_iff_dvd]
      exact ⟨q*i.val, by ring⟩
  refine ⟨0, ?_, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last =>
      simp only [witness, Fin.lastCases_last, sum_neg_distrib]
      rw [sum_comm]
      simp [H]
    | cast i => simpa [witness] using H i
  · intro j
    simp [witness, Fin.sum_univ_castSucc]

theorem surplus {q : ℕ} (hh : 4 ≤ h) (hq : ¬ 2 ∣ q)
    (C : ZMod (2*h) → ℕ) (lo : ∀ a ∈ pool h, q ≤ C a)
    (pair : ∀ a ∈ pool h, C a = q → ∀ y, y+y = a → 2 ∣ C y) :
    (h-1)*q + (if h = 4 then 1 else 2) ≤ ∑ a ∈ pool h, C a := by
  let D := fun a => C a - q
  have HD : ∑ a ∈ pool h, C a = (h-1)*q + ∑ a ∈ pool h, D a := by
    calc
      _ = ∑ a ∈ pool h, (q + D a) := sum_congr rfl (fun a ha => by
        dsimp [D]; have := lo a ha; omega)
      _ = _ := by rw [sum_add_distrib, sum_const, pool_card, smul_eq_mul]
  rw [HD]
  apply Nat.add_le_add_left
  have mem (j : ℕ) (hj : 1 ≤ j) (hj' : j < h) : ev h j ∈ pool h :=
    mem_image.mpr ⟨j,mem_Ico.mpr ⟨hj,hj'⟩,rfl⟩
  have charge (x y : ZMod (2*h)) (hx : x ∈ pool h) (hy : y ∈ pool h)
      (he : x+x = y) : ∃ a ∈ pool h, (a=x ∨ a=y) ∧ 1 ≤ D a := by
    by_cases e : C y = q
    · have hd := pair y hy e x he
      refine ⟨x,hx,Or.inl rfl,?_⟩
      have := lo x hx
      dsimp [D]; omega
    · refine ⟨y,hy,Or.inr rfl,?_⟩
      have := lo y hy
      dsimp [D]; omega
  obtain ⟨a,ha,ea,da⟩ := charge _ _ (mem 1 (by omega) (by omega))
    (mem 2 (by omega) (by omega)) (by unfold ev; rw [← Nat.cast_add])
  split
  · exact da.trans (single_le_sum (f := D) (fun _ _ => Nat.zero_le _) ha)
  · rename_i hn
    have he : ev h (h-1) + ev h (h-1) = ev h (h-2) := by
      unfold ev
      rw [← Nat.cast_add, show 2*(h-1)+2*(h-1) = 2*(h-2) + 2*h by omega,
        Nat.cast_add, ZMod.natCast_self, add_zero]
    obtain ⟨b,hb,eb,db⟩ := charge _ _ (mem (h-1) (by omega) (by omega))
      (mem (h-2) (by omega) (by omega)) he
    have hab : a ≠ b := by
      intro e
      rcases ea with ea | ea <;> rcases eb with eb | eb <;>
        rw [ea, eb] at e <;> have := ev_inj (by omega) (by omega) e <;> omega
    have sub : ({a,b} : Finset _) ⊆ pool h := by
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    have H := sum_le_sum_of_subset_of_nonneg (f := D) sub (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair hab] at H
    omega

theorem obstruction {N k : ℕ} (hh : 4 ≤ h) (hk : 1 ≤ k)
    (hn : N+1 = h*(2*k+1)) (rep : Representable (witness h N) r) :
    (2*h-1)*(2*k+1) < r := by
  obtain ⟨p,c,H⟩ := rep
  let q := 2*k+1
  have qodd : ¬2 ∣ q := by unfold q; omega
  have hn' : N+1 = h*q := hn
  have hN : h ≤ N := by
    have H1 := Nat.mul_le_mul_left h (show 2 ≤ q by unfold q; omega)
    omega
  have ar : (2*h-1)*q + q = 2*(N+1) := by
    rw [hn', ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), Nat.mul_assoc]
  have ar' : (h-1)*q + (N+1) = (2*h-1)*q := by
    have hl : (h-1)*q + q = N+1 := by
      rw [hn', ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    omega
  by_contra hr
  have hr' : r ≤ (2*h-1)*q := le_of_not_gt hr
  let C := fun a => cnt c a univ
  have HC (a) (ha : a ∈ pool h) :
      q ≤ C a ∧ (C a = q → ∀ y, y+y = a → 2 ∣ C y) := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    obtain ⟨hj1,hj2⟩ := mem_Ico.mp hj
    let i : Fin N := ⟨j,by omega⟩
    have hne : ev h j ≠ 0 := by
      intro he
      have hz : ev h j = ev h 0 := by simpa [ev] using he
      have := ev_inj hj2 (by omega) hz
      omega
    have hi (l) : witness h N i.castSucc l = ev h j := by
      simp only [witness, Fin.lastCases_castSucc]; simp [base,i,show j ≠ 0 by omega]
    obtain ⟨le,par⟩ := row H i.castSucc _ hne hi
    change 2*(N+1) ≤ r + C (ev h j) at le
    refine ⟨by omega, fun eq => par ?_ ⟩
    change r + C (ev h j) = _
    omega
  have L := surplus hh qodd C (fun a ha => (HC a ha).1) (fun a ha => (HC a ha).2)
  let i : Fin N := ⟨0,by omega⟩
  have U := budget H i.castSucc (by intro j; simp only [witness, Fin.lastCases_castSucc]; simp [base,i])
  change (∑ a ∈ pool h, C a) + N + (if 2 ∣ N then 0 else 1) ≤ r at U
  by_cases he : h = 4
  · have e : N+1 = 4*q := he ▸ hn'
    rw [if_pos he] at L
    rw [if_neg (show ¬ 2 ∣ N by omega)] at U
    omega
  · rw [if_neg he] at L; omega

/-- The proposed ceiling is exactly (m-1)q since m q = 2 n. -/
theorem counterexamples (h k : ℕ) (hh : 4 ≤ h) (hk : 1 ≤ k) :
    ∃ A : Square (2*h) (h*(2*k+1)), SemiMagic A ∧
      ∀ r, Representable A r → 2*(2*h-1)*(h*(2*k+1)) + 2*h ≤ (2*h)*r := by
  generalize hn : h*(2*k+1) = n
  cases n with
  | zero =>
    have hpos := Nat.mul_pos (show 0 < h by omega) (show 0 < 2*k+1 by omega)
    omega
  | succ N =>
    refine ⟨witness h N, magic hn.symm, fun r rep => ?_⟩
    have le := Nat.mul_le_mul_left (2*h) (obstruction hh hk hn.symm rep)
    rw [← hn]
    change 2*(2*h-1)*(h*(2*k+1)) + 2*h ≤ _
    rw [show 2*(2*h-1)*(h*(2*k+1)) + 2*h = (2*h)*((2*h-1)*(2*k+1)+1) by ring]
    exact le

#print axioms counterexamples

/- In the two new families below, N denotes the number of columns before the last. -/
variable {N : ℕ}
def wt (c : Fin r → ZMod m) (w : ZMod m → ℕ) (s : Finset (Fin r)) :=
  ∑ t ∈ s, w (c t)
theorem cols (p : Fin r → Equiv.Perm (Fin n)) (c : Fin r → ZMod m)
    (w : ZMod m → ℕ) (j : Fin n) :
    ∑ i, wt c w (hits p i j) = wt c w univ := by
  unfold wt hits
  have aux (i : Fin n) (t : Fin r) : p t i = j ↔ (p t).symm j = i := (p t).apply_eq_iff_eq_symm_apply.trans eq_comm
  simp only [aux]
  exact sum_fiberwise univ (fun t => (p t).symm j) (fun t => w (c t))

theorem weight_le (c : Fin r → ZMod m) (w : ZMod m → ℕ) (hw : ∀ a, w a ≤ 1)
    (s : Finset (Fin r)) : wt c w s ≤ s.card := by
  simpa only [smul_eq_mul, mul_one] using
    sum_le_card_nsmul s (fun t => w (c t)) 1 (fun _ _ => hw _)

theorem cap {A : Square m (N+1)} {p : Fin r → Equiv.Perm (Fin (N+1))}
    {c : Fin r → ZMod m} (rep : ∀ i j, A i j = ∑ t, c t * (if p t i = j then 1 else 0))
    (i : Fin (N+1)) (a : ZMod m) (ha : a ≠ 0)
    (hi : ∀ j : Fin N, A i j.castSucc = a) :
    2*N + (hits p i (Fin.last N)).card + cnt c a (hits p i (Fin.last N)) ≤ r + cnt c a univ := by
  let f := fun j => (hits p i j).card + cnt c a (hits p i j)
  have H : ∑ j, f j = r + cnt c a univ := by
    have hcard := sum_fiberwise univ (fun t => p t i) (fun _ => (1 : ℕ))
    simp only [sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_fin] at hcard
    unfold f cnt hits
    rw [sum_add_distrib, hcard, sum_fiberwise]
  have lo (j : Fin N) (_ : j ∈ univ) : 2 ≤ f j.castSucc := by
    apply (cell c a ha _ ?_).1
    rw [← hi j, rep]
    simp [hits, sum_filter]
  have L := sum_le_sum lo
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at L
  rw [Fin.sum_univ_castSucc] at H
  unfold f at H L
  omega

theorem zero_one (c : Fin r → ZMod m) (s : Finset (Fin r)) (hs : s.card ≤ 1)
    (he : ∑ t ∈ s, c t = 0) (w : ZMod m → ℕ) (hw : w 0 = 0) : wt c w s = 0 := by
  by_cases h0 : s.card = 0
  · simp [wt, card_eq_zero.mp h0]
  obtain ⟨x,rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
  rw [sum_singleton] at he
  simp only [wt, sum_singleton, he, hw]

def stripe (a b : ZMod m) (N : ℕ) : Fin (N+1) → ZMod m :=
  Fin.lastCases b (fun _ => a)

def grid (l : ℕ) (a b c d e : Fin (l+4) → ZMod m) : Square m (l+4) :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun _ => e))))

theorem sum_grid {M : Type} [AddCommMonoid M] (l : ℕ) (f : Fin (l+4) → M) :
    ∑ i, f i = f 0 + (f (Fin.succ 0) + (f (Fin.succ (Fin.succ 0)) +
        (f (Fin.succ (Fin.succ (Fin.succ 0))) +
          ∑ i : Fin l, f i.succ.succ.succ.succ))) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]

def A4 (l : ℕ) : Square 4 (l+4) :=
  grid l (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3) (stripe 2 0 (l+3))
def A6 (l : ℕ) : Square 6 (l+4) :=
  grid l (fun _ => 2) (fun _ => 2) (fun _ => 4) (stripe 5 2 (l+3)) (stripe 1 4 (l+3))

theorem shape {l : ℕ} (a b c d e : Fin (l+4) → ZMod m) (i : Fin (l+4)) :
    grid l a b c d e i = a ∨ grid l a b c d e i = b ∨ grid l a b c d e i = c ∨
    grid l a b c d e i = d ∨ grid l a b c d e i = e := by
  induction i using Fin.cases with
  | zero => simp only [grid, Fin.cases_succ, Fin.cases_zero, true_or, or_true, eq_self]
  | succ i =>
    induction i using Fin.cases with
    | zero => simp only [grid, Fin.cases_succ, Fin.cases_zero, true_or, or_true, eq_self]
    | succ i =>
      induction i using Fin.cases with
      | zero => simp only [grid, Fin.cases_succ, Fin.cases_zero, true_or, or_true, eq_self]
      | succ i =>
        induction i using Fin.cases <;> simp only [grid, Fin.cases_succ, Fin.cases_zero, true_or, or_true, eq_self]

theorem magic4 (l k : ℕ) (hl : l+4 = 4*k+2) : SemiMagic (A4 l) := by
  have h : (l : ZMod 4) = 2 := by
    apply (ZMod.natCast_eq_natCast_iff l 2 4).2
    unfold Nat.ModEq; omega
  refine ⟨2,?_,?_⟩
  · intro i
    unfold A4
    rcases shape (m := 4) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 3)
      (stripe 2 0 (l+3)) i with e|e|e|e|e <;> rw [e] <;>
      simp [stripe, Fin.sum_univ_castSucc, nsmul_eq_mul, h] <;> decide
  · intro j
    rw [sum_grid l]
    simp only [A4,grid,Fin.cases_zero,Fin.cases_succ]
    induction j using Fin.lastCases <;> simp [stripe,nsmul_eq_mul,h] <;> decide

theorem magic6 (l k : ℕ) (hl : l+4 = 6*k+3) : SemiMagic (A6 l) := by
  have h : (l : ZMod 6) = 5 := by
    apply (ZMod.natCast_eq_natCast_iff l 5 6).2
    unfold Nat.ModEq; omega
  refine ⟨0,?_,?_⟩
  · intro i
    unfold A6
    rcases shape (m := 6) (fun _ => 2) (fun _ => 2) (fun _ => 4)
      (stripe 5 2 (l+3)) (stripe 1 4 (l+3)) i with e|e|e|e|e <;> rw [e] <;>
      simp [stripe, Fin.sum_univ_castSucc, nsmul_eq_mul, h] <;> decide
  · intro j
    rw [sum_grid l]
    simp only [A6,grid,Fin.cases_zero,Fin.cases_succ]
    induction j using Fin.lastCases <;> simp [stripe,nsmul_eq_mul,h] <;> decide

def nz4 (x : ZMod 4) : ℕ := if x = 0 then 0 else 1
def is2 (x : ZMod 4) : ℕ := if x = 2 then 1 else 0
lemma nz4_sum (c : Fin r → ZMod 4) :
    wt c nz4 univ = cnt c 1 univ + cnt c 2 univ + cnt c 3 univ := by
  unfold wt cnt
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  exact fun i _ => (show ∀ x : ZMod 4, nz4 x = (if x=1 then 1 else 0) +
    (if x=2 then 1 else 0) + (if x=3 then 1 else 0) by decide) (c i)

lemma two_one (c : Fin r → ZMod 4) (s : Finset (Fin r)) (h : s.card ≤ 2)
    (hn : ∑ t ∈ s, c t ≠ 0) : wt c is2 s ≤ 1 := by
  by_cases he : s.card = 2
  · obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp he
    rw [sum_pair hxy] at hn
    unfold wt
    rw [sum_pair hxy]
    exact (show ∀ a b : ZMod 4, a+b ≠ 0 → is2 a + is2 b ≤ 1 by decide) _ _ hn
  exact (weight_le c is2 (by decide) s).trans (by omega)

theorem four {l k : ℕ} (hk : 2 ≤ k) (hl : l+4 = 4*k+2)
    (rep : Representable (A4 l) r) : 6*k+4 ≤ r := by
  obtain ⟨p,c,H⟩ := rep
  by_contra! hr
  let J := Fin.last (l+3)
  let S := fun i => hits p i J
  let i0 : Fin (l+4) := 0
  let i1 : Fin (l+4) := Fin.succ 0
  let i2 : Fin (l+4) := Fin.succ (Fin.succ 0)
  let i3 : Fin (l+4) := Fin.succ (Fin.succ (Fin.succ 0))
  let tail := fun i : Fin l => i.succ.succ.succ.succ
  have a0 (j) : A4 l i0 j = 1 := rfl
  have a1 (j) : A4 l i1 j = 1 := rfl
  have a2 (j) : A4 l i2 j = 1 := rfl
  have a3 (j) : A4 l i3 j = 3 := rfl
  have a4 (i : Fin l) (j : Fin (l+3)) : A4 l (tail i) j.castSucc = 2 := by
    simp only [A4,grid,tail,Fin.cases_succ,stripe,Fin.lastCases_castSucc]
  have valS (i) : ∑ t ∈ S i, c t = A4 l i J := by rw [H]; simp [S,hits,sum_filter]
  have z (i) : ∑ t ∈ S (tail i), c t = 0 := by
    rw [valS]; simp only [A4,grid,tail,Fin.cases_succ,stripe,J,Fin.lastCases_last]
  have e1 := (row H i0 1 (by decide) a0).1
  have e3 := (row H i3 3 (by decide) a3).1
  have total := weight_le c nz4 (by decide) univ
  rw [nz4_sum, card_univ, Fintype.card_fin] at total
  have top (i) (a : ZMod 4) (ha : a ≠ 0) (hi : ∀ j, A4 l i j = a) :
      2*(l+3) + (S i).card ≤ r + cnt c a univ :=
    le_trans (Nat.le_add_right _ _) (cap H i a ha (fun _ => hi _))
  have t0 := top _ _ (by decide : (1 : ZMod 4) ≠ 0) a0
  have t1 := top _ _ (by decide : (1 : ZMod 4) ≠ 0) a1
  have t2 := top _ _ (by decide : (1 : ZMod 4) ≠ 0) a2
  have t3 := top _ _ (by decide : (3 : ZMod 4) ≠ 0) a3
  have bot (i) : 2*(l+3) + (S (tail i)).card + cnt c 2 (S (tail i)) ≤ r + cnt c 2 univ :=
    cap H (tail i) 2 (by decide) (a4 i)
  have sumcol (w : ZMod 4 → ℕ) : wt c w univ = wt c w (S i0) + (wt c w (S i1) +
      (wt c w (S i2) + (wt c w (S i3) + ∑ i : Fin l, wt c w (S (tail i))))) := by
    rw [← cols p c w J, sum_grid l]
  have b := bot ⟨0,by omega⟩
  by_cases h : cnt c 2 univ < 2*k+1
  · have zero (i) : wt c nz4 (S (tail i)) = 0 := by
      have := bot i
      exact zero_one c _ (by omega) (z i) _ rfl
    have W := sumcol nz4
    rw [nz4_sum, sum_eq_zero (fun i _ => zero i)] at W
    have u0 := weight_le c nz4 (by decide) (S i0)
    have u1 := weight_le c nz4 (by decide) (S i1)
    have u2 := weight_le c nz4 (by decide) (S i2)
    have u3 := weight_le c nz4 (by decide) (S i3)
    omega
  · have zero (i) : wt c is2 (S (tail i)) = 0 := by
      have := bot i
      by_cases small : (S (tail i)).card ≤ 1
      · exact zero_one c _ small (z i) _ rfl
      change cnt c 2 (S (tail i)) = 0
      omega
    have W := sumcol is2
    rw [sum_eq_zero (fun i _ => zero i)] at W
    have e : wt c is2 univ = cnt c 2 univ := rfl
    have u0 := two_one c (S i0) (by omega) (by rw [valS,a0]; decide)
    have u1 := two_one c (S i1) (by omega) (by rw [valS,a1]; decide)
    have u2 := two_one c (S i2) (by omega) (by rw [valS,a2]; decide)
    have u3 := two_one c (S i3) (by omega) (by rw [valS,a3]; decide)
    omega
#print axioms four

def par6 := ZMod.castHom (show 2 ∣ 6 by decide) (ZMod 2)
def odd6 (x : ZMod 6) := (par6 x).val

lemma parity6 (c : Fin r → ZMod 6) (s : Finset (Fin r)) :
    2 ∣ wt c odd6 s ↔ par6 (∑ t ∈ s, c t) = 0 := by
  rw [← ZMod.natCast_zmod_eq_zero_iff_dvd]
  simp [wt, odd6, map_sum, ZMod.natCast_zmod_val]

lemma parity_prefix {A : Square 6 (N+1)} {p : Fin r → Equiv.Perm (Fin (N+1))}
    {c : Fin r → ZMod 6} (rep : ∀ i j, A i j = ∑ t, c t * (if p t i = j then 1 else 0))
    (i : Fin (N+1)) (hi : ∀ j : Fin N, par6 (A i j.castSucc) ≠ 0) :
    N + wt c odd6 (hits p i (Fin.last N)) ≤ wt c odd6 univ := by
  let f := fun j => wt c odd6 (hits p i j)
  have H : ∑ j, f j = wt c odd6 univ := by
    unfold f wt hits; rw [sum_fiberwise]
  have L (j : Fin N) (_ : j ∈ univ) : 1 ≤ f j.castSucc := by
    by_contra! bad
    apply hi j
    rw [rep]
    have hh : ∑ t ∈ hits p i j.castSucc, c t =
        ∑ t, c t * (if p t i = j.castSucc then 1 else 0) := by simp [hits, sum_filter]
    rw [← hh, ← parity6]
    show 2 ∣ f j.castSucc
    omega
  rw [Fin.sum_univ_castSucc] at H
  have l := sum_le_sum L
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at l
  rw [← H]
  exact Nat.add_le_add_right l _

theorem six {l k : ℕ} (hk : 1 ≤ k) (hl : l+4 = 6*k+3)
    (rep : Representable (A6 l) r) : 10*k+6 ≤ r := by
  obtain ⟨p,c,H⟩ := rep
  by_contra! hr
  let J := Fin.last (l+3)
  let S := fun i => hits p i J
  let i0 : Fin (l+4) := 0
  let i1 : Fin (l+4) := Fin.succ 0
  let i2 : Fin (l+4) := Fin.succ (Fin.succ 0)
  let i3 : Fin (l+4) := Fin.succ (Fin.succ (Fin.succ 0))
  let tail := fun i : Fin l => i.succ.succ.succ.succ
  have a0 (j) : A6 l i0 j = 2 := rfl
  have a1 (j) : A6 l i1 j = 2 := rfl
  have a2 (j) : A6 l i2 j = 4 := rfl
  have a3 : l+3 + wt c odd6 (S i3) ≤ wt c odd6 univ := by
    apply parity_prefix H
    intro j
    simp only [i3,A6,grid,Fin.cases_succ,Fin.cases_zero,stripe,Fin.lastCases_castSucc]
    decide
  have a4 (i) : l+3 + wt c odd6 (S (tail i)) ≤ wt c odd6 univ := by
    apply parity_prefix H
    intro j
    simp only [tail,A6,grid,Fin.cases_succ,stripe,Fin.lastCases_castSucc]
    decide
  have H2 := row H i0 2 (by decide) a0
  have H4 := row H i2 4 (by decide) a2
  have L2 := H2.1
  have L4 := H4.1
  have total : cnt c 2 univ + cnt c 4 univ + wt c odd6 univ ≤ r := by
    unfold cnt wt
    rw [← sum_add_distrib, ← sum_add_distrib]
    have L := weight_le c (fun a => (if a = 2 then 1 else 0) + (if a = 4 then 1 else 0)
        + odd6 a) (by decide) univ
    rw [card_univ,Fintype.card_fin] at L
    exact L
  have extra : 4*k+3 ≤ cnt c 2 univ + cnt c 4 univ := by
    by_contra! bad
    have even := H2.2 (by omega) 4 (by decide)
    omega
  have top (i) (a : ZMod 6) (ha : a ≠ 0) (hi : ∀ j, A6 l i j = a)
      (he : par6 a = 0) (hc : cnt c a univ ≤ 2*k+2) : wt c odd6 (S i) ≤ 2 := by
    have c1 : 2*(l+3) + (S i).card + cnt c a (S i) ≤ r + cnt c a univ :=
      cap H i a ha (fun _ => hi _)
    have c2 := weight_le c odd6 (by decide) (S i)
    have c3 : 2 ∣ wt c odd6 (S i) := by
      rw [parity6]
      have e : ∑ t ∈ S i, c t = A6 l i J := by rw [H]; simp [S,hits,sum_filter]
      rw [e,hi,he]
    omega
  have u0 := top i0 2 (by decide) a0 (by decide) (by omega)
  have u1 := top i1 2 (by decide) a1 (by decide) (by omega)
  have u2 := top i2 4 (by decide) a2 (by decide) (by omega)
  have zero (i) : wt c odd6 (S (tail i)) = 0 := by have := a4 i; omega
  have W : wt c odd6 univ = wt c odd6 (S i0) + (wt c odd6 (S i1) +
      (wt c odd6 (S i2) + (wt c odd6 (S i3) + ∑ i : Fin l, wt c odd6 (S (tail i))))) := by
    rw [← cols p c odd6 J, sum_grid l]
  rw [sum_eq_zero (fun i _ => zero i)] at W
  omega

#print axioms six

/-- For every even modulus m = 2h at least 4, and every k at least 2,
the extrapolation at order h(2k+1) is too small by at least one. -/
theorem all_even (h k : ℕ) (hh : 2 ≤ h) (hk : 2 ≤ k) :
    ∃ A : Square (2*h) (h*(2*k+1)), SemiMagic A ∧
      ∀ r, Representable A r → (2*h-1)*(2*k+1) + 1 ≤ r := by
  generalize hn : h*(2*k+1) = n
  by_cases h2 : h = 2
  · subst h
    subst n
    rw [show 2*(2*k+1) = (4*k-2)+4 by omega]
    refine ⟨A4 (4*k-2), magic4 _ k (by omega), fun r hr => ?_⟩
    have H := four hk (by omega : 4*k-2+4 = 4*k+2) hr
    omega
  by_cases h3 : h = 3
  · subst h
    subst n
    rw [show 3*(2*k+1) = (6*k-1)+4 by omega]
    refine ⟨A6 (6*k-1), magic6 _ k (by omega), fun r hr => ?_⟩
    have H := six (by omega : 1 ≤ k) (by omega : 6*k-1+4 = 6*k+3) hr
    omega
  cases n with
  | zero =>
    have := Nat.mul_pos (show 0 < h by omega) (show 0 < 2*k+1 by omega)
    omega
  | succ N =>
    exact ⟨witness h N, magic hn.symm, fun _ rep =>
      obstruction (by omega) (by omega : 1 ≤ k) hn.symm rep⟩

#print axioms all_even
end EvenObstruction
