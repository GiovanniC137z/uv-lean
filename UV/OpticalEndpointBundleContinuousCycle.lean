import UV.OpticalEndpointBundleSquareWord

/-! The cyclic integral from display 469. Each list node integrates a new independent variable. The proof treats arbitrary measurable complex kernels and includes the two-edge cycle. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace Magnetic

variable {Z:Type} [MeasurableSpace Z] {μ:Measure Z} [SFinite μ]

namespace SquareEdge
def walk (B:SquareEdge μ) : List (SquareEdge μ)→Z × Z→ℝ≥0∞
  | [] => fun x=>‖B.K x‖ₑ
  | A::l => sewAbs μ (fun x=>‖A.K x‖ₑ) (walk B l)

theorem walk_sq (B:SquareEdge μ) (l:List (SquareEdge μ)) :
    Measurable (walk B l) ∧
    (∫⁻ z,(walk B l z)^2 ∂μ.prod μ)≤((l.map SquareEdge.D).prod*B.D)^2 := by
  induction l with
  | nil=>simpa only [walk,List.map_nil,List.prod_nil,one_mul] using And.intro B.m.enorm B.h
  | cons A l ih=>
    rw [walk,List.map_cons,List.prod_cons,mul_assoc]
    exact ⟨sewAbs_m A.m.enorm ih.1,sewAbs_sq A.m.enorm ih.1 A.h ih.2⟩

theorem cyclic_integral (A B:SquareEdge μ) (l:List (SquareEdge μ)) :
    (∫⁻ x,∫⁻ y,‖A.K (x,y)‖ₑ*walk B l (y,x) ∂μ ∂μ)≤A.D*((l.map SquareEdge.D).prod*B.D) ∧
      A.D*((l.map SquareEdge.D).prod*B.D)≠⊤ := by
  have q:=walk_sq B l
  have t:Measurable (fun z:Z × Z=>walk B l (z.2,z.1)):=q.1.comp measurable_swap
  have r:(∫⁻ z:Z × Z,walk B l (z.2,z.1)^2 ∂μ.prod μ)≤((l.map SquareEdge.D).prod*B.D)^2:=by
    rw [lintegral_prod _ (t.pow_const (2:ℕ)).aemeasurable,
      lintegral_lintegral_swap (f:=fun x y=>walk B l (y,x)^2) (t.pow_const (2:ℕ)).aemeasurable,
      ←lintegral_prod _ (q.1.pow_const (2:ℕ)).aemeasurable]
    exact q.2
  constructor
  · have j:=two_squares A.m.enorm t A.h r
    rw [lintegral_prod _ (A.m.enorm.mul t).aemeasurable] at j
    exact j
  refine ENNReal.mul_ne_top A.finite (ENNReal.mul_ne_top ?_ B.finite)
  clear q t r
  induction l with
  | nil=>simp
  | cons a l ih=>
    rw [List.map_cons,List.prod_cons]
    exact ENNReal.mul_ne_top a.finite ih
end SquareEdge

end Magnetic

end UV.OpticalMoment
