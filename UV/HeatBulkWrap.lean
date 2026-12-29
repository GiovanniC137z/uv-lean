import UV.HeatBulkString

/-! Summing the three twisted entries and the three finite differences with their separate deterministic prices. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Fluctuation
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
variable {c p q:ℝ}


open Periodic
variable {W:Type} [Countable W] {k J:W→ℝ} {f:W→Path Ω} {A B C:Path Ω}
theorem wrap (a:∀ w,Pulse μ c (k w) (f w))
    (hk:HasSum k p) (hj:HasSum (fun w=>k w*J w^2) q)
    (h:∀ x t s,HasSum (fun w=>f w x t s) (A x t s))
    (h₁:∀ x t s,HasSum (fun w=>unit (J w)*f w x t s) (B x t s))
    (h₂:∀ x t s,HasSum (fun w=>unit (-J w)*f w x t s) (C x t s)):
    Charged μ c p q A B C:=by
  obtain ⟨l,hl,d⟩:=first (fun w=>(a w).1) hk hj
  refine ⟨Pulse.hasSum a hk h,?_,?_,?_,l,?_,?_,d⟩
  · exact Pulse.hasSum (fun w=>((a w).scale (z:=fun _=>unit (J w))
      (fun _=>(unit_size _).le)).grow (one_mul _).le) hk h₁
  · exact Pulse.hasSum (fun w=>((a w).scale (z:=fun _=>unit (-J w))
      (fun _=>(unit_size _).le)).grow (one_mul _).le) hk h₂
  · apply Pulse.hasSum (fun w=>((a w).scale (z:=fun _=>(unit (J w)-1)+(unit (-J w)-1))
      (fun _=>unit_second _)).grow (mul_comm ..).le) hj
    intro x t s
    simp only [add_mul,sub_mul,one_mul]
    exact ((h₁ x t s).sub (h x t s)).add ((h₂ x t s).sub (h x t s))
  · apply Pulse.hasSum (fun w=>(a w).scale (z:=fun _=>unit (J w)-1)
      (fun _=>unit_lip _)) hl
    intro x t s
    simp only [sub_mul,one_mul]
    exact (h₁ x t s).sub (h x t s)
  · apply Pulse.hasSum (fun w=>(a w).scale (z:=fun _=>unit (-J w)-1)
      (fun _=>(unit_lip _).trans_eq (abs_neg _))) hl
    intro x t s
    simp only [sub_mul,one_mul]
    exact (h₂ x t s).sub (h x t s)

end Fluctuation
end UV.HeatBulk
