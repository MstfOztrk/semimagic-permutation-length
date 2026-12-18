import LowerSM
import Mathlib.Order.Filter.AtTopBot.Basic
namespace SemimagicAsymptotic
open Filter

/-- This definition spells out f(n) = o(n) for nonnegative integer sequences. -/
def sublinear (f : ℕ → ℕ) := ∀ q : ℕ, ∀ᶠ n in atTop, q * f n ≤ n

/-- A scaled error estimate. The two inequalities encode an absolute difference. -/
theorem error_band (m n : ℕ) (hm : 2 ≤ m) (hn : m ≤ n) :
    2*(m-1)*n ≤ m*B m n + 52*m*m ∧ m*B m n ≤ 2*(m-1)*n + 52*m*m := by
  obtain ⟨lo,hi⟩ := sandwich m n hm hn
  refine ⟨?_,hi⟩
  have iden : 2*n-1+1=2*n := by omega
  have h : (2*n-1+1)*(m-1) = 2*n*(m-1) := by rw [iden]
  have k : m ≤ m*m := le_mul_of_one_le_right (by omega) (by omega)
  nlinarith only [lo,h,k,Nat.sub_le m 1]

/-- For every q>0 the distance between B/n and 2-2/m is eventually at most 1/q.
    All denominators are cleared before the comparison. -/
theorem moving (f : ℕ → ℕ) (hf : ∀ᶠ n in atTop, 2 ≤ f n)
    (ho : sublinear f) (q : ℕ) :
    ∀ᶠ n in atTop, q*(2*(f n-1)*n) ≤ q*(f n*B (f n) n) + f n*n ∧
      q*(f n*B (f n) n) ≤ q*(2*(f n-1)*n) + f n*n := by
  filter_upwards [hf,ho 1,ho (q*52)] with n hm hn hq
  obtain ⟨lo,hi⟩ := error_band (f n) n hm (by omega)
  have he := Nat.mul_le_mul_left (f n) hq
  constructor
  · linarith only [Nat.mul_le_mul_left q lo,he]
  · linarith only [Nat.mul_le_mul_left q hi,he]

/-- When m²=o(n), the error relative to the scale n/m tends to zero. -/
theorem second_order (f : ℕ → ℕ) (hf : ∀ᶠ n in atTop, 2 ≤ f n)
    (ho : sublinear (fun n => f n*f n)) (q : ℕ) :
    ∀ᶠ n in atTop, q*(2*(f n-1)*n) ≤ q*(f n*B (f n) n) + n ∧
      q*(f n*B (f n) n) ≤ q*(2*(f n-1)*n) + n := by
  filter_upwards [hf,ho 1,ho (q*52)] with n hm hn hq
  have h : f n ≤ f n*f n := le_mul_of_one_le_right (by omega) (by omega)
  obtain ⟨lo,hi⟩ := error_band (f n) n hm (by omega)
  constructor
  · linarith only [Nat.mul_le_mul_left q lo,hq]
  · linarith only [Nat.mul_le_mul_left q hi,hq]

/-- If the modulus diverges and is sublinear, B/n tends to two.
    The conclusion is |B/n - 2| ≤ 1/q eventually, with denominators cleared. -/
theorem tends_two (f : ℕ → ℕ) (hf : Tendsto f atTop atTop)
    (ho : sublinear f) (q : ℕ) :
    ∀ᶠ n in atTop, q*(2*n) ≤ q*B (f n) n+n ∧ q*B (f n) n ≤ q*(2*n)+n := by
  have hh := hf.eventually (eventually_ge_atTop 2)
  filter_upwards [hh,hf.eventually (eventually_ge_atTop (4*q)),moving f hh ho (2*q)]
    with n hm hq hb
  have sub : f n-1+1=f n := by omega
  have iden : 2*q*(2*(f n-1)*n)+4*q*n = 2*q*(2*f n*n) := by
    have t := congrArg (fun a => 4*q*a*n) sub
    dsimp only at t
    linarith only [t]
  have h1 := Nat.mul_le_mul_right n hq
  constructor
  · by_contra! bad
    have v := Nat.mul_lt_mul_of_pos_left bad (show 0 < f n by omega)
    linarith only [hb.1,v,iden,h1]
  · by_contra! bad
    have v := Nat.mul_lt_mul_of_pos_left bad (show 0 < f n by omega)
    linarith only [hb.2,v,iden,Nat.zero_le (4*q*n),Nat.zero_le (f n*n)]

#print axioms moving
#print axioms second_order
#print axioms tends_two
end SemimagicAsymptotic
