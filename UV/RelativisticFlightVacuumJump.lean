import UV.RelativisticFlightVacuumRadial

/-! The complete second-quantized magnetic kinetic correction. Every occupied slot contributes, in either species, with all off-diagonal orbital overlaps at fixed residual. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
variable {cal:Bool} (M:Model cal)
variable {n:ℕ} (u:SpinFrame n)

def jump (e:ℝ) (d:Chart) (x y:C (Occupied n)):ℂ:=
  ∑' s:Residual n,piece M u s e d all x y

theorem residual_finite (e:ℝ) (x:C (Occupied n)):
    ∃ F:Finset (Residual n),∀ s∉F,∀ r z,displacementOp M u s e r z (x.val r)=0:=by
  rcases x with ⟨x,hx⟩
  dsimp only
  induction hx using Submodule.span_induction with
  | zero=>exact ⟨∅,by simp⟩
  | add a b _ _ h k=>
    obtain ⟨F,f⟩:=h
    obtain ⟨G,g⟩:=k
    refine ⟨F∪G,fun s w r z=>?_⟩
    rw [Pi.add_apply,map_add,f s (fun t=>w (Finset.mem_union_left _ t)),
      g s (fun t=>w (Finset.mem_union_right _ t)),add_zero]
  | smul c a _ h=>
    obtain ⟨F,f⟩:=h
    refine ⟨F,fun s w r z=>?_⟩
    rw [Pi.smul_apply,map_smul,f s w,smul_zero]
  | mem a k=>
    obtain ⟨f,v,_,rfl⟩:=k
    refine ⟨v.support.biUnion shadows,fun s w r z=>?_⟩
    rw [map_smul,op_supported M u s e r z v w,smul_zero]

theorem jump_admissible (e:ℝ) (d:Chart) (h:unitFrame u):
    Admissible (d.lift (embed (fibres n))) (jump M u e d):=by
  apply sum_control (b:=fun s=>piece M u s e d all) (fun s=>piece_admissible M u s e d h)
  intro x
  obtain ⟨F,k⟩:=residual_finite M u e x
  refine ⟨F,fun s w y=>?_⟩
  simp only [piece,Chart.potential,Chart.insert,slot,element,overlap,k s w,inner_zero_left,
    mul_zero,integral_zero]

end UV.WilsonForm.FlightVacuum
