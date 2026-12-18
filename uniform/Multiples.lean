import AllEven
namespace EvenObstruction
open Finset
variable {m N r h : ℕ}
variable [NeZero m]

def rest (a : ZMod m) := (univ.erase 0).erase a
lemma inside {x a : ZMod m} : x ∈ rest a ↔ x ≠ a ∧ x ≠ 0 := by simp [rest]

lemma twist {x a : ZMod m} (aa : a+a=0) (hx : x ∈ rest a) : x+a ∈ rest a := by
  obtain ⟨h1,h2⟩ := inside.mp hx
  rw [inside]
  exact ⟨fun e => h2 (add_right_cancel (e.trans (zero_add a).symm)),
    fun e => h1 (add_right_cancel (e.trans aa.symm))⟩

lemma flip_sum {a : ZMod m} (aa : a+a=0) (f : ZMod m → ℕ) :
    ∑ x ∈ rest a, f (x+a) = ∑ x ∈ rest a, f x := by
  apply sum_bij (fun x _ => x+a)
  · exact fun _ hx => twist aa hx
  · exact fun _ _ _ _ e => add_right_cancel e
  · exact fun x hx => ⟨x+a,twist aa hx,by rw [add_assoc,aa,add_zero]⟩
  · intros; rfl

lemma pair_cell (c : Fin r → ZMod m) {a x : ZMod m} (aa : a+a=0) (hx : x ∈ rest a)
    (s : Finset (Fin r)) (hs : ∑ t ∈ s, c t = x ∨ ∑ t ∈ s, c t = x+a) :
    2 + cnt c a s ≤ s.card + cnt c x s + cnt c (x+a) s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases existsA : ∃ t ∈ s, c t = a
    · obtain ⟨t,ht,he⟩ := existsA
      have e := sum_erase_add s c ht
      rw [he] at e
      have pp : ∑ u ∈ s.erase t, c u = x ∨ ∑ u ∈ s.erase t, c u = x+a := by
        rcases hs with h|h
        · right
          rw [← h,← e,add_assoc,aa,add_zero]
        · left; exact add_right_cancel (e.trans h)
      have L := ih _ (erase_ssubset ht) pp
      have E (b) : cnt c b (s.erase t) + (if a=b then 1 else 0) = cnt c b s := by
        unfold cnt
        rw [← he]
        exact sum_erase_add s (fun u => if c u = b then 1 else 0) ht
      have card := card_erase_add_one ht
      have z := E a
      rw [if_pos rfl] at z
      have := E (x+a)
      have ex := E x
      omega
    · have z : cnt c a s = 0 := sum_eq_zero (fun t ht => if_neg (fun e => existsA ⟨t,ht,e⟩))
      rcases hs with h|h
      · have := (cell c x (inside.mp hx).2 s h).1
        omega
      · have := (cell c (x+a) (inside.mp (twist aa hx)).2 s h).1
        omega

lemma pair_row {A : Square m (N+1)} {p : Fin r → Equiv.Perm (Fin (N+1))}
    {c : Fin r → ZMod m} (rep : ∀ i j, A i j = ∑ t, c t * (if p t i = j then 1 else 0))
    (i : Fin (N+1)) {x a : ZMod m} (aa : a+a=0) (hx : x ∈ rest a)
    (hi : A i = stripe x (x+a) N) :
    2*(N+1) + cnt c a univ ≤ r + cnt c x univ + cnt c (x+a) univ := by
  have K (j) (_ : j ∈ univ) := pair_cell c aa hx (hits p i j) (by
    have hj : ∑ t ∈ hits p i j, c t = A i j := by rw [rep];simp [hits,sum_filter]
    rw [hj,hi]
    induction j using Fin.lastCases <;> simp [stripe])
  have H := sum_le_sum K
  have hc := sum_fiberwise univ (fun t => p t i) (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul,mul_one,card_univ,Fintype.card_fin] at hc
  simp only [sum_add_distrib,cnt,hits,sum_fiberwise,hc,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul] at H
  rw [mul_comm 2]; exact H

lemma total_c (c : Fin r → ZMod m) {a : ZMod m} (ha : a ≠ 0) :
    (∑ x ∈ rest a, cnt c x univ) + cnt c a univ ≤ r := by
  have am : a ∈ (univ : Finset (ZMod m)).erase 0 := by simp [ha]
  unfold rest
  rw [sum_erase_add _ (fun x => cnt c x univ) am]
  unfold cnt
  rw [sum_comm]
  have hh (t : Fin r) (_ : t ∈ univ) :
      (∑ x ∈ (univ : Finset (ZMod m)).erase 0, if c t = x then 1 else 0 : ℕ) ≤ 1 := by
    simp; split <;> decide
  simpa using sum_le_sum hh

lemma size_rest {a : ZMod m} (ha : a ≠ 0) : (rest a).card = m-2 := by
  simp [rest,card_erase_of_mem,ha,ZMod.card, Nat.sub_sub]

lemma quota {A : Square m (N+1)} {p : Fin r → Equiv.Perm (Fin (N+1))}
    {c : Fin r → ZMod m} (rep : ∀ i j, A i j = ∑ t, c t * (if p t i = j then 1 else 0))
    {a : ZMod m} (ha : a ≠ 0) (aa : a+a=0)
    (rows : ∀ x ∈ rest a, ∃ i, A i = stripe x (x+a) N)
    {q : ℕ} (hm : 4 ≤ m) (eq : 2*(N+1) = m*q) (hr : r+q ≤ 2*(N+1)) :
    cnt c a univ ≤ q := by
  by_contra! big
  have L (x) (hx : x ∈ rest a) : q+q ≤ cnt c x univ + cnt c (x+a) univ := by
    obtain ⟨i,hi⟩ := rows x hx
    have := pair_row rep i aa hx hi
    omega
  have h := sum_le_sum L
  rw [sum_add_distrib,sum_add_distrib, flip_sum aa (fun x => cnt c x univ), sum_const,
    size_rest ha, smul_eq_mul] at h
  have B := total_c c ha
  have ar : (m-2)*q + 2*q = m*q := by
    rw [← add_mul, Nat.sub_add_cancel (by omega)]
  omega

omit [NeZero m] in
lemma zero_cost (c : Fin r → ZMod m) {a : ZMod m} (ha : a ≠ 0)
    (s : Finset (Fin r)) (hs : ∑ i ∈ s, c i = 0)
    (hc : s.card + cnt c a s ≤ 2) : cnt c a s = 0 := by
  by_cases small : s.card ≤ 1
  · exact zero_one c s small hs (fun x => if x = a then 1 else 0) (if_neg (Ne.symm ha))
  omega

abbrev Idx (a : ZMod m) (L : ℕ) := (↥(rest a)) ⊕ (Fin 2 ⊕ Fin L)
def label {a : ZMod m} {L : ℕ} (u : Fin 2 → ZMod m) : Idx a L → ZMod m :=
  Sum.elim (fun x => x.val) (Sum.elim u (fun _ => a))

lemma not_all (c : Fin r → ZMod m) {a x : ZMod m} (aa : a+a=0) (hx : x ∈ rest a)
    (s : Finset (Fin r)) (e : ∑ t ∈ s, c t = x) : cnt c a s < s.card := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases ex : ∃ t ∈ s, c t = a
    · obtain ⟨t,ht,he⟩ := ex
      have E := sum_erase_add s c ht
      rw [he] at E
      have L := ih _ (erase_ssubset ht) (twist aa hx) (by rw [← e,← E,add_assoc,aa,add_zero])
      have C := sum_erase_add s (fun i => if c i = a then (1:ℕ) else 0) ht
      simp only [he, if_true]  at C
      have := card_erase_add_one ht
      unfold cnt at *
      omega
    · have z : cnt c a s = 0 := by
        unfold cnt; apply sum_eq_zero; exact fun t ht => if_neg (fun h => ex ⟨t,ht,h⟩)
      rw [z]
      by_contra! bad
      rw [card_eq_zero.mp (by omega : s.card = 0),sum_empty] at e
      exact (inside.mp hx).2 e.symm

lemma block_lower {a : ZMod m} (ha : a ≠ 0) (aa : a+a=0) (hm : 4 ≤ m)
    {L q : ℕ} (hL : 0 < L) (hq : 3*m+2 < q) (eq : 2*(N+1) = m*q)
    (u : Fin 2 → ZMod m) (hu : ∀ i, u i ∈ rest a)
    (e : Fin (N+1) ≃ Idx a L) (A : Square m (N+1))
    (hh : ∀ i, A i = stripe (label u (e i)) (label u (e i)+a) N)
    (rep : Representable A r) : 2*(N+1) < r+q := by
  obtain ⟨p,c,H⟩ := rep
  by_contra! hr
  have hs (x) (hx : x ∈ rest a) : ∃ i, A i = stripe x (x+a) N := by
    refine ⟨e.symm (.inl ⟨x,hx⟩),?_⟩
    rw [hh, Equiv.apply_symm_apply]; rfl
  have U := quota H ha aa hs hm eq hr
  let J := Fin.last N
  let B := fun i => cnt c a (hits p i J)
  have low : q ≤ cnt c a univ + 2 := by
    let i := e.symm (.inr (.inr ⟨0,hL⟩))
    have hi (j : Fin N) : A i j.castSucc = a := by
      rw [hh]; simp [i,label,stripe]
    have := cap H i a ha hi
    omega
  have z (j : Fin L) : B (e.symm (.inr (.inr j))) = 0 := by
    let i := e.symm (.inr (.inr j))
    have hi (v : Fin N) : A i v.castSucc = a := by rw [hh]; simp [i,label,stripe]
    have K := cap H i a ha hi
    apply zero_cost c ha
    · change ∑ t ∈ hits p i J, c t = 0
      have E : ∑ t ∈ hits p i J, c t = A i J := by rw [H];simp [hits,sum_filter]
      rw [E,hh]; simp [i,label,stripe,J,aa]
    · change (hits p i (Fin.last N)).card + cnt c a (hits p i (Fin.last N)) ≤ 2
      omega
  let D := fun x => cnt c x univ + 1 - q
  have bound (i) {x} (hx : x ∈ rest a) (hi : label u (e i) = x) :
      B i + q ≤ cnt c x univ + 1 := by
    have pre (j : Fin N) : A i j.castSucc = x := by rw [hh,hi];simp [stripe]
    have K := cap H i x (inside.mp hx).2 pre
    have E : ∑ t ∈ hits p i J, c t = x+a := by
      have f : ∑ t ∈ hits p i J, c t = A i J := by rw [H];simp [hits,sum_filter]
      rw [f,hh,hi];simp [J,stripe]
    have L1 := not_all c aa (twist aa hx) _ E
    unfold B; unfold J at L1 ⊢
    omega
  have dsize (x) (hx : x ∈ rest a) : D x + q = cnt c x univ + 1 := by
    have := bound (e.symm (.inl ⟨x,hx⟩)) hx (by rw [Equiv.apply_symm_apply];rfl)
    unfold D; omega
  have T : ∑ x ∈ rest a, D x ≤ m := by
    have L1 := sum_congr rfl dsize
    simp only [sum_add_distrib, sum_const, smul_eq_mul, size_rest ha, mul_one] at L1
    have ar : (m-2)*q + 2*q = m*q := by rw [← add_mul,Nat.sub_add_cancel (by omega)]
    have := total_c c ha
    omega
  have top (i : Fin 2) : B (e.symm (.inr (.inl i))) ≤ m := by
    have K := bound (e.symm (.inr (.inl i))) (hu i) (by rw [Equiv.apply_symm_apply];rfl)
    have W := (single_le_sum (f := D) (fun _ _ => Nat.zero_le _) (hu i)).trans T
    unfold D at W; omega
  have all : ∑ x : ↥(rest a), B (e.symm (.inl x)) ≤ m := by
    have es : (∑ x ∈ rest a, D x) = ∑ x : ↥(rest a), D x := sum_subtype (rest a) (fun _ => Iff.rfl) D
    rw [es] at T
    refine le_trans ?_ T
    apply sum_le_sum
    intro x _
    have := bound (e.symm (.inl x)) x.property (by rw [Equiv.apply_symm_apply];rfl)
    unfold D; omega
  have C : ∑ i, B i = cnt c a univ := cols p c (fun x => if x=a then 1 else 0) J
  rw [← Equiv.sum_comp e.symm B] at C

  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fin.sum_univ_two,sum_eq_zero (fun j _ => z j)] at C
  have t0 := top 0
  have t1 := top 1
  omega

lemma cancels [NeZero (2*h)] :
    ∑ x ∈ rest (h : ZMod (2*h)), x = 0 := by
  have aa : (h : ZMod (2*h)) + h = 0 := by
    rw [← Nat.cast_add,← two_mul,ZMod.natCast_self]
  have an : -(h : ZMod (2*h)) = h := neg_eq_of_add_eq_zero_right aa
  apply sum_involution (fun x _ => -x)
  · intros; simp
  · intro x hx _ e
    have E : ((2*x.val : ℕ) : ZMod (2*h)) = 0 := by
      rw [Nat.cast_mul, Nat.cast_two, ZMod.natCast_zmod_val, two_mul x]
      exact neg_eq_iff_add_eq_zero.mp e
    have dv := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp E
    have pos := ZMod.val_lt x
    obtain ⟨u,hu⟩ := dv
    have hu2 : u < 2 := by
      apply Nat.lt_of_not_ge; intro big
      have := Nat.mul_le_mul_left (2*h) big
      omega
    have ne := inside.mp hx
    rcases (show u=0 ∨ u=1 by omega) with rfl|rfl
    · rw [mul_zero] at hu
      exact ne.2 ((ZMod.val_eq_zero x).mp (by omega))
    · rw [mul_one] at hu
      apply ne.1
      rw [← ZMod.natCast_zmod_val x, show x.val = h by omega]
  · intros; simp
  · intro x hx
    obtain ⟨h1,h2⟩ := inside.mp hx
    rw [inside]
    exact ⟨fun e => h1 (by rw [← neg_neg x,e,an]),neg_ne_zero.mpr h2⟩

theorem multiples (h k : ℕ) (hh : 2 ≤ h) (hk : 3*h+2 ≤ k) :
    ∃ A : Square (2*h) (2*h*k), SemiMagic A ∧
      ∀ r, Representable A r → (2*h-1)*(2*k)+1 ≤ r := by
  haveI : NeZero (2*h) := ⟨by omega⟩
  let a : ZMod (2*h) := h
  have ha : a ≠ 0 := by
    intro e
    have E := congrArg ZMod.val e
    unfold a at E
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at E; omega
  have aa : a+a=0 := by unfold a; rw [← Nat.cast_add,← two_mul,ZMod.natCast_self]
  let u : Fin 2 → ZMod (2*h) := ![1, a-1]
  have ha1 : a ≠ 1 := by
    intro e
    have E := congrArg ZMod.val e
    unfold a at E
    rw [ZMod.val_natCast_of_lt (by omega),← Nat.cast_one (R := ZMod (2*h)),
      ZMod.val_natCast_of_lt (by omega)] at E; omega
  have hn1 : (1 : ZMod (2*h)) ≠ 0 := by
    rw [← Nat.cast_one (R := ZMod (2*h))]; intro he
    have dv := (ZMod.natCast_zmod_eq_zero_iff_dvd 1 (2*h)).mp he
    have := Nat.le_of_dvd (by decide : 0 < 1) dv; omega
  have hu (i) : u i ∈ rest a := by
    rw [inside]
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact ⟨ha1.symm,hn1⟩
    · change a-1 ≠ a ∧ a-1 ≠ 0
      exact ⟨fun e => hn1 (by simpa using (sub_eq_self.mp e)),sub_ne_zero.mpr ha1⟩
  have hn := Nat.mul_le_mul_left (2*h) (show 2 ≤ k by omega)
  let L := 2*h*(k-1)
  have HL : L + 2*h = 2*h*k := by
    unfold L; rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  generalize en : 2*h*k = n at *
  cases n with
  | zero => omega
  | succ N =>
    have hc : Fintype.card (Idx a L) = N+1 := by
      simp only [Idx,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,size_rest ha]
      omega
    let e := (Fintype.equivFinOfCardEq hc).symm
    let F := fun i => label u (e i)
    have FS : ∑ i, F i = a := by
      unfold F
      rw [Equiv.sum_comp e (label u),Fintype.sum_sum_type,Fintype.sum_sum_type,Fin.sum_univ_two]
      have R : ∑ x : ↥(rest a), (x.val : ZMod (2*h)) = 0 := by
        have K : (∑ x ∈ rest a, x) = ∑ x : ↥(rest a), (x.val : ZMod (2*h)) :=
          sum_subtype (rest a) (fun _ => Iff.rfl) id
        rw [← K]; exact cancels
      change (∑ x : ↥(rest a), (x.val : ZMod (2*h))) + ((1 + (a-1)) + ∑ _ : Fin L, a) = a
      rw [R, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      have hz : (L : ZMod (2*h)) = 0 := by unfold L; rw [Nat.cast_mul,ZMod.natCast_self,zero_mul]
      rw [hz];simp
    let A : Square (2*h) (N+1) := fun i => stripe (F i) (F i+a) N
    have hn0 : ((N+1 : ℕ) : ZMod (2*h)) = 0 := by
      rw [← en,Nat.cast_mul,ZMod.natCast_self,zero_mul]
    refine ⟨A,⟨a,?_,?_⟩,?_⟩
    · intro i
      simp only [A,stripe,Fin.sum_univ_castSucc,Fin.lastCases_castSucc,Fin.lastCases_last,
        sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [← add_assoc,← add_one_mul,← Nat.cast_add_one,hn0,zero_mul,zero_add]
    · intro j
      induction j using Fin.lastCases with
      | cast j => simpa [A,stripe] using FS
      | last =>
        simp only [A,stripe,Fin.lastCases_last,sum_add_distrib,FS,sum_const,card_univ,
          Fintype.card_fin,nsmul_eq_mul,hn0,zero_mul,add_zero]
    intro r rep
    have eq : 2*(N+1) = 2*h*(2*k) := by rw [← en];ring
    have res := block_lower ha aa (by omega : 4 ≤ 2*h) (by omega : 0 < L)
      (by omega : 3*(2*h)+2 < 2*k) eq u hu e A (fun _ => rfl) rep
    have ar : (2*h-1)*(2*k)+2*k = 2*h*(2*k) := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
    omega

#print axioms multiples

/-- For every even modulus m >= 4, all sufficiently large n with m | 2n
need at least one more term in the worst case than the integral leading term. -/
theorem integral_obstruction (h t : ℕ) (hh : 2 ≤ h) (ht : 6*h+4 ≤ t) :
    ∃ A : Square (2*h) (h*t), SemiMagic A ∧
      ∀ r, Representable A r → (2*h-1)*t + 1 ≤ r := by
  obtain ⟨k,hk⟩ : ∃ k, t = 2*k ∨ t = 2*k+1 := ⟨t/2,by omega⟩
  rcases hk with rfl|rfl
  · rw [show h*(2*k) = 2*h*k by ring]
    exact multiples h k hh (by omega)
  · exact all_even h k hh (by omega)

#print axioms integral_obstruction
end EvenObstruction
