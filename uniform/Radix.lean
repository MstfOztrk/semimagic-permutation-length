import Digit
namespace SemimagicAsymptotic
variable {n m : ℕ}

def extra (m s t : ℕ) := 4*(m-1)+1+fee (4*m+1) s + fee (4*m+1) t

lemma radices (m : ℕ) (hm : 13 ≤ m) :
    ∃ s t : ℕ, m ≤ (2*s+1)*(2*t+1)+1 ∧ extra m s t ≤ 52*m := by
  unfold extra fee
  by_cases a : m ≤ 16
  · exact ⟨1,2,by omega,by omega⟩
  by_cases d : m ≤ 26
  · exact ⟨2,2,by omega,by omega⟩
  by_cases e : m ≤ 36
  · exact ⟨2,3,by omega,by omega⟩
  by_cases f : m ≤ 50
  · exact ⟨3,3,by omega,by omega⟩
  by_cases g : m ≤ 64
  · exact ⟨3,4,by omega,by omega⟩
  let k := (m-2).sqrt
  let s := (k+1)/2
  have hk : k*k ≤ m-2 := Nat.sqrt_le _
  have hl : m-2 < k.succ*k.succ := Nat.lt_succ_sqrt _
  have hu : k.succ ≤ 2*s+1 := by unfold s;omega
  have hu' := Nat.mul_le_mul hu hu
  refine ⟨s,s,by omega,?_⟩
  have ma : m-1+1=m := by omega
  by_cases small : s ≤ 4
  · have ss := Nat.mul_le_mul small small
    nlinarith only [ss,small,g,ma]
  have kl : 2*s ≤ k+1 := by unfold s;omega
  have kk : 2*s-1 ≤ k := by omega
  have sk := (Nat.mul_le_mul kk kk).trans hk
  have hsub : 2*s-1+1=2*s := by omega
  have km : 4*s*s+3 ≤ m+4*s := by
    have h' : (2*s-1+1)*(2*s-1+1) = 2*s*(2*s) := by rw [hsub]
    have h'' : m-2+2=m := by omega
    nlinarith only [sk,hsub,h',h'']
  have hs : 5 ≤ s := by omega
  nlinarith only [km,hs,ma,Nat.mul_le_mul_left s hs]

lemma correction [NeZero m] (m2 : 2 ≤ m) (H : Square m n) (hh : Reg H 0)
    (W : Mat n ℕ) (hw : Reg W (4*m+1))
    (supp : ∀ i j, W i j = 0 → H i j = 0) :
    ∃ r, Representable H r ∧ 4*(m-1)+1+r ≤ 52*m := by
  obtain ⟨X,hx,eq,size,zero⟩ := smallLift H hh
  have sp := fun i j z => zero i j (supp i j z)
  rw [← eq]
  by_cases low : m ≤ 12
  · obtain ⟨r,rep,bound⟩ := sparse m X hx size W hw sp
    refine ⟨r,rep,?_⟩
    have iden : m-1+1=m := by omega
    have ul : m-1 ≤ 11 := by omega
    nlinarith only [bound,iden,Nat.mul_le_mul_right m ul,m2]
  obtain ⟨s,t,prod,cost⟩ := radices m (by omega)
  let b := 2*s+1
  let c := 2*t+1
  haveI : NeZero b := ⟨by unfold b;omega⟩
  haveI : NeZero c := ⟨by unfold c;omega⟩
  have bd (i j) : |X i j| ≤ (b:ℤ)*c := by
    have p : (m:ℤ) ≤ (b:ℤ)*c + 1 := by exact_mod_cast prod
    have u := size i j
    omega
  obtain ⟨Y,Z,hy,hz,hid,sy,sz,z0⟩ := splitDigit X hx bd
  obtain ⟨r,rz,cr⟩ := digit (b:=b) (s:=s) rfl m Z hz sz W hw
    (fun i j z => (z0 i j (sp i j z)).2)
  obtain ⟨p,ry,cp⟩ := digit (b:=c) (s:=t) rfl m Y hy sy W hw
    (fun i j z => (z0 i j (sp i j z)).1)
  unfold extra at cost
  exact ⟨_,combine_int X Z Y hid rz ry,by omega⟩

end SemimagicAsymptotic
