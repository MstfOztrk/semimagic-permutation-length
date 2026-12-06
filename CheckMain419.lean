import SemimagicAsymptotic419

open Filter
open scoped Topology

#check (SemimagicAsymptotic.main :
  ∀ (m : ℕ), 2 ≤ m →
    Tendsto (fun n : ℕ => (SemimagicAsymptotic.B m n : ℝ) / (n : ℝ)) atTop
      (𝓝 (2 - 2 / (m : ℝ))))
#print axioms SemimagicAsymptotic.main
