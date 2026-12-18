import UniformSM
import Multiples

namespace SemimagicAsymptotic
open Finset
variable {m N k n r : ℕ}

lemma attained (hm : 2 ≤ m) (n : ℕ) : UniformBound m n (B m n) :=
  show B m n ∈ {R | UniformBound m n R} from Nat.sInf_mem
    (show {R | UniformBound m n R}.Nonempty from ⟨_,uniform_bound m n hm⟩)

lemma avoid (m N : ℕ) : ∃ d : ZMod m, ∀ a : ZMod m, a ≠ 0 → d - N*a ≠ 0 := by
  by_cases h : ∃ x : ZMod m, (N:ZMod m)*x = 1
  · obtain ⟨x,hx⟩ := h
    refine ⟨0,fun a ha he => ha ?_⟩
    have eq := (sub_eq_zero.mp he).symm
    calc
      a = ((N:ZMod m)*x)*a := by rw [hx,one_mul]
      _ = ((N:ZMod m)*a)*x := by ring
      _ = 0 := by rw [eq,zero_mul]
  · exact ⟨1,fun a _ he => h ⟨a,(sub_eq_zero.mp he).symm⟩⟩

def stripes (m N : ℕ) (d : ZMod m) (i : Fin N) : Fin (N+1) → ZMod m :=
  let a : ZMod m := ↑(i.val+1)
  Fin.lastCases (d - N*a) (fun _ => a)

def testSquare (m N : ℕ) (d : ZMod m) : Square m (N+1) :=
  Fin.lastCases (fun j => d - ∑ i, stripes m N d i j) (stripes m N d)

lemma test_magic (m N : ℕ) (d : ZMod m) : SemiMagic (testSquare m N d) := by
  have h (i : Fin N) : ∑ j, stripes m N d i j = d := by
    simp [stripes,Fin.sum_univ_castSucc,nsmul_eq_mul];ring
  refine ⟨d,?_,?_⟩
  · intro i
    induction i using Fin.lastCases with
    | cast i => simpa [testSquare] using h i
    | last =>
      simp only [testSquare,Fin.lastCases_last,sum_sub_distrib]
      rw [sum_comm (f := fun j i => stripes m N d i j)]
      simp [h,nsmul_eq_mul];ring
  · intro j
    simp [testSquare,Fin.sum_univ_castSucc]

lemma distinct_count (a : Fin k → ZMod m) (ha : Function.Injective a) (c : Fin r → ZMod m) :
    ∑ i, EvenObstruction.cnt c (a i) univ ≤ r := by
  unfold EvenObstruction.cnt
  rw [sum_comm]
  have h (t : Fin r) : (∑ i, if c t = a i then 1 else 0 : ℕ) ≤ 1 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    apply card_le_one.mpr
    intro i hi j hj
    exact ha ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  simpa using sum_le_sum (s := univ) (fun t _ => h t)

lemma lower_test [NeZero m] (hk : k ≤ N) (km : k < m) (d : ZMod m)
    (hd : ∀ a : ZMod m, a ≠ 0 → d - N*a ≠ 0)
    (hr : Representable (testSquare m N d) r) : (2*N+1)*k ≤ (k+1)*r := by
  obtain ⟨p,c,rep⟩ := hr
  let a : Fin k → ZMod m := fun i => ↑(i.val+1)
  have val (i) : (a i).val = i.val+1 := ZMod.val_natCast_of_lt (by omega)
  have inj : Function.Injective a := by
    intro i j hij
    apply Fin.ext
    have e := congrArg ZMod.val hij
    rw [val,val] at e;omega
  have bound (i : Fin k) : 2*N+1 ≤ r + EvenObstruction.cnt c (a i) univ := by
    have nz : a i ≠ 0 := by
      intro he
      have h := val i
      rw [he,ZMod.val_zero] at h;omega
    let u : Fin N := Fin.castLE hk i
    have h := EvenObstruction.cap (A:=testSquare m N d) (p:=p) (c:=c) rep u.castSucc
      (a i) nz (fun j => by simp [testSquare,stripes,a,u])
    have pos : 0 < (EvenObstruction.hits p u.castSucc (Fin.last N)).card := by
      by_contra! h0
      have emp := card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
      have eq : testSquare m N d u.castSucc (Fin.last N) =
          ∑ t ∈ EvenObstruction.hits p u.castSucc (Fin.last N), c t := by
        rw [rep];simp [EvenObstruction.hits,sum_filter]
      rw [emp,sum_empty] at eq
      apply hd (a i) nz
      simpa [testSquare,stripes,u,a] using eq
    omega
  have l := sum_le_sum (s := univ) (fun i _ => bound i)
  rw [sum_const,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,smul_eq_mul] at l
  have z := distinct_count a inj c
  rw [mul_comm (2*N+1),add_mul,one_mul]
  omega

theorem lower_B (hm : 2 ≤ m) (hn : 1 ≤ n) (hk : k < n) (km : k < m) :
    (2*n-1)*k ≤ (k+1)*B m n := by
  cases n with
  | zero => omega
  | succ N =>
    haveI : NeZero m := ⟨by omega⟩
    obtain ⟨d,hd⟩ := avoid m N
    obtain ⟨r,h,rep⟩ := attained hm (N+1) _ (test_magic m N d)
    rw [show 2*(N+1)-1=2*N+1 by omega]
    exact (lower_test (k:=k) (by omega) km d hd rep).trans (Nat.mul_le_mul_left _ h)

theorem sandwich (m n : ℕ) (hm : 2 ≤ m) (hn : m ≤ n) :
    (2*n-1)*(m-1) ≤ m*B m n ∧ m*B m n ≤ 2*(m-1)*n + 52*m*m := by
  have h := lower_B (k:=m-1) hm (by omega : 1 ≤ n) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h
  exact ⟨h,uniform_B m n hm⟩

theorem even_gap (h t : ℕ) (hh : 2 ≤ h) (ht : 6*h+4 ≤ t) :
    (2*h-1)*t + 1 ≤ B (2*h) (h*t) ∧ B (2*h) (h*t) ≤ (2*h-1)*t + 104*h := by
  obtain ⟨A,ha,lo⟩ := EvenObstruction.integral_obstruction h t hh ht
  have hp : 0 < 2*h := by omega
  obtain ⟨r,hr,rep⟩ := attained (m:=2*h) (by omega) (h*t) A ha
  refine ⟨(lo r rep).trans hr,?_⟩
  have ub := uniform_B (2*h) (h*t) (by omega)
  by_contra! bad
  have u := Nat.mul_lt_mul_of_pos_left bad hp
  linarith only [ub,u]

#print axioms lower_B
#print axioms sandwich
#print axioms even_gap
end SemimagicAsymptotic
