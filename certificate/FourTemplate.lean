import SemimagicAudit

namespace SemimagicAudit.Four
open scoped BigOperators
open Finset

-- PERMUTATIONS

def generator (word : ℕ) (t : Fin 6) : ℕ := word / 64 ^ t.val % 64
def coefficient (g : ℕ) : ZMod 3 := if g = 0 then 0 else if g % 2 = 1 then 1 else 2
def permutation (g : ℕ) : Equiv.Perm (Fin 4) := perm4 ⟨((g - 1) / 2) % 24, Nat.mod_lt _ (by decide)⟩

def value (word : ℕ) (i j : Fin 4) : ZMod 3 :=
  ∑ t : Fin 6, coefficient (generator word t) *
    (if (permutation (generator word t)) i = j then 1 else 0)

def digit (k : ℕ) (i j : Fin 3) : ZMod 3 := (k / 3^(3*i.val+j.val) % 3 : ℕ)

-- Each permutation map occupies eight bits, two bits per output column.
def packedPerms : ℕ := PACKED_PERMS
def fastIndex (w i : ℕ) : ℕ := packedPerms / 2^(8*w+2*i) % 4
def fastCoefficient (g : ℕ) : ℕ := if g = 0 then 0 else if g % 2 = 1 then 1 else 2
def fastStep (word slot : ℕ) : ℕ := word / 64^slot % 64

theorem fastIndex_eq (p : Fin 24) (i : Fin 4) : fastIndex p.val i.val = (perm4 p i).val := by
  have h : ∀ (u : Fin 24) (v : Fin 4), fastIndex u.val v.val = (perm4 u v).val := by decide
  exact h p i

def fastSum (f : ℕ → ℕ) : ℕ := f 0 + f 1 + f 2 + f 3 + f 4 + f 5

def fastValue (word i j : ℕ) : ℕ := fastSum fun t =>
  let g := fastStep word t
  if fastIndex (((g-1)/2)%24) i = j then fastCoefficient g else 0

def checkWord (k word : ℕ) : Bool :=
  (fastSum (fun t => fastCoefficient (fastStep word t)) % 3 == 1) &&
  (List.range 3).all (fun i => (List.range 3).all fun j => fastValue word i j % 3 == k / 3^(3*i+j) % 3)

theorem fastSum_eq (f : ℕ → ℕ) : (∑ t : Fin 6, f t.val) = fastSum f := by
  simp [Fin.sum_univ_succ, fastSum, add_assoc]

theorem coefficient_nat (g : ℕ) : coefficient g = (fastCoefficient g : ZMod 3) := by
  unfold coefficient fastCoefficient
  split_ifs <;> simp

theorem fastValue_eq (word : ℕ) (i j : Fin 4) : (fastValue word i.val j.val : ZMod 3) = value word i j := by
  unfold fastValue value
  rw [← fastSum_eq]
  push_cast
  apply sum_congr rfl
  intro t _
  have he := fastIndex_eq ⟨((generator word t-1)/2)%24, Nat.mod_lt _ (by decide)⟩ i
  change fastIndex _ _ = (permutation (generator word t) i).val at he
  change (if fastIndex (((generator word t-1)/2)%24) i.val = j.val then
     (fastCoefficient (generator word t) : ZMod 3) else 0) = _
  rw [he]
  by_cases h : permutation (generator word t) i = j
  · simp [h, coefficient_nat]
  · have hn : (permutation (generator word t) i).val ≠ j.val := fun h' => h (Fin.ext h')
    simp [h, hn]

def checkBlock (start : ℕ) : List ℕ → Bool
  | [] => true
  | w :: ws => checkWord start w && checkBlock (start+1) ws

def ValidBlock (start count : ℕ) : Prop := ∀ k, start ≤ k → k < start+count →
  ∃ word, checkWord k word = true

theorem certifyBlock {start count : ℕ} (words : List ℕ) (hlen : words.length = count)
    (hcheck : checkBlock start words = true) : ValidBlock start count := by
  subst count
  induction words generalizing start with
  | nil => intro k hk1 hk2; simp at hk2; omega
  | cons w ws ih =>
    intro k h₁ h₂
    have hh := Bool.and_eq_true_iff.mp hcheck
    by_cases he : k = start
    · exact ⟨w, he ▸ hh.1⟩
    · exact ih (start := start+1) hh.2 k (by omega) (by simp at h₂; omega)

set_option maxRecDepth 3000
set_option maxHeartbeats 0

-- BLOCKS

theorem validBlock_join {s a b : ℕ} (left : ValidBlock s a) (right : ValidBlock (s+a) b) :
    ValidBlock s (a+b) := by
  intro k hlo hhi
  by_cases h : k < s+a
  · exact left k hlo h
  · exact right k (by omega) (by omega)

-- JOIN

theorem unpack_coordinates (x : Fin 3 → Fin 3 → ℕ) (hx : ∀ i j, x i j < 3) :
    ∃ k < 19683, ∀ i j : Fin 3, k / 3^(3*i.val+j.val) % 3 = x i j := by
  let k := x 0 0 + 3*x 0 1 + 9*x 0 2 + 27*x 1 0 + 81*x 1 1 + 243*x 1 2
    + 729*x 2 0 + 2187*x 2 1 + 6561*x 2 2
  have h00 := hx 0 0
  have h01 := hx 0 1
  have h02 := hx 0 2
  have h10 := hx 1 0
  have h11 := hx 1 1
  have h12 := hx 1 2
  have h20 := hx 2 0
  have h21 := hx 2 1
  have h22 := hx 2 2
  refine ⟨k, by dsimp [k]; omega, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [k]
  all_goals first | (change _ = x 0 0; omega) | (change _ = x 0 1; omega) |
    (change _ = x 0 2; omega) | (change _ = x 1 0; omega) | (change _ = x 1 1; omega) |
    (change _ = x 1 2; omega) | (change _ = x 2 0; omega) | (change _ = x 2 1; omega) |
    (change _ = x 2 2; omega)

theorem determined (A B : Fin 4 → Fin 4 → ZMod 3) (d : ZMod 3)
    (ar : ∀ i, ∑ j, A i j = d) (ac : ∀ j, ∑ i, A i j = d)
    (br : ∀ i, ∑ j, B i j = d) (bc : ∀ j, ∑ i, B i j = d)
    (h : ∀ i j : Fin 3, A i.castSucc j.castSucc = B i.castSucc j.castSucc) : A = B := by
  have hrow (i : Fin 3) (j : Fin 4) : A i.castSucc j = B i.castSucc j := by
    refine Fin.lastCases ?_ (fun j => h i j) j
    have ha := ar i.castSucc
    have hb := br i.castSucc
    rw [Fin.sum_univ_castSucc] at ha hb
    have hs := ha.trans hb.symm
    simp_rw [h i] at hs
    exact add_left_cancel hs
  funext i j
  refine Fin.lastCases ?_ (fun i => hrow i j) i
  have ha := ac j
  have hb := bc j
  rw [Fin.sum_univ_castSucc] at ha hb
  have hs := ha.trans hb.symm
  simp_rw [fun i : Fin 3 => hrow i j] at hs
  exact add_left_cancel hs

theorem checkWord_sound (A : Fin 4 → Fin 4 → ZMod 3)
    (ar : ∀ i, ∑ j, A i j = 1) (ac : ∀ j, ∑ i, A i j = 1)
    (k word : ℕ) (h : checkWord k word = true)
    (hx : ∀ i j : Fin 3, A i.castSucc j.castSucc = digit k i j) : Representable A 6 := by
  obtain ⟨hcoef, hcoords⟩ := Bool.and_eq_true_iff.mp h
  have hcoef' : (∑ t : Fin 6, coefficient (generator word t)) = 1 := by
    have he := congrArg (fun x : ℕ => (x : ZMod 3)) (beq_iff_eq.mp hcoef)
    change ((fastSum (fun t => fastCoefficient (fastStep word t)) % 3 : ℕ) : ZMod 3) =
      ((1 : ℕ) : ZMod 3) at he
    rw [ZMod.natCast_mod, ← fastSum_eq] at he
    push_cast at he
    simpa only [coefficient_nat, generator, fastStep, Nat.cast_one] using he
  have hcoords' (i j : Fin 3) : value word i.castSucc j.castSucc = digit k i j := by
    have hi : i.val ∈ List.range 3 := List.mem_range.mpr i.isLt
    have hj : j.val ∈ List.range 3 := List.mem_range.mpr j.isLt
    have he := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hcoords _ hi) _ hj)
    have he' := congrArg (fun x : ℕ => (x : ZMod 3)) he
    change ((fastValue word i.val j.val % 3 : ℕ) : ZMod 3) = digit k i j at he'
    rw [ZMod.natCast_mod] at he'
    exact (fastValue_eq word i.castSucc j.castSucc).symm.trans he'
  have br (i : Fin 4) : ∑ j, value word i j = 1 := by
    unfold value
    rw [sum_comm]
    simp only [← mul_sum]
    simpa using hcoef'
  have bc (j : Fin 4) : ∑ i, value word i j = 1 := by
    unfold value
    rw [sum_comm]
    simp only [← mul_sum]
    have he (t : Fin 6) (i : Fin 4) :
        permutation (generator word t) i = j ↔ i = (permutation (generator word t)).symm j :=
      (permutation (generator word t)).eq_symm_apply.symm
    simpa [he] using hcoef'
  have ha := determined A (value word) 1 ar ac br bc (fun i j => (hx i j).trans (hcoords' i j).symm)
  exact ⟨fun t => permutation (generator word t), fun t => coefficient (generator word t),
    fun i j => congrFun (congrFun ha i) j⟩

theorem order_four_one (A : Fin 4 → Fin 4 → ZMod 3)
    (ar : ∀ i, ∑ j, A i j = 1) (ac : ∀ j, ∑ i, A i j = 1) : Representable A 6 := by
  obtain ⟨k, hk, he⟩ := unpack_coordinates (fun i j => (A i.castSucc j.castSucc).val)
    (fun i j => ZMod.val_lt _)
  obtain ⟨word, hw⟩ := allBlocks k (by omega) (by omega)
  apply checkWord_sound A ar ac k word hw
  intro i j
  unfold digit
  rw [he i j, ZMod.natCast_zmod_val]

theorem myerson_verified : MyersonConjecture := myerson_iff_order_four_one.mpr order_four_one

#print axioms order_four_one
#print axioms myerson_verified

end SemimagicAudit.Four
