import UV.OpticalEndpointBundleOpen

/-! The integrated diagonal is the ordinary absolutely summable basis trace. Both Hilbert–Schmidt factors are essential for the exchange. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace Magnetic


variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Z:Type} [MeasurableSpace Z] {ν:Measure Z}

variable [CompleteSpace H]
variable {I:Type} [Countable I] {b:HilbertBasis I ℂ H}
variable {w:Waves Z H} {μ:Measure Z} [SFinite μ]

omit [SFinite μ] in
theorem Waves.diagonal (t:w.tight μ) {U V:H→L[ℂ]H} {D E:ℝ≥0∞}
    (h:HS b U D) (k:HS b V E) (d:D≠⊤) (e:E≠⊤) :
    (∫ z,⟪w.ψ z,U (V (w.ψ z))⟫ ∂μ)=∑' i,⟪V.adjoint (b i),U (b i)⟫ := by
  let f:=fun (i:I) (z:Z)=>⟪V.adjoint (b i),w.ψ z⟫*⟪w.ψ z,U (b i)⟫
  have eq (z:Z) : (∑' i,f i z)=⟪w.ψ z,U (V (w.ψ z))⟫ := by
    rw [←ContinuousLinearMap.adjoint_inner_left,←b.tsum_inner_mul_inner]
    exact tsum_congr fun i=>by
      dsimp only [f]
      rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left,mul_comm]
  have r (i:I) : (∫⁻ z,‖f i z‖ₑ ∂μ)≤‖V.adjoint (b i)‖ₑ*‖U (b i)‖ₑ := by
    simp only [f,enorm_mul]
    exact two_squares ((stronglyMeasurable_const.inner w.m).measurable.enorm)
      (w.coeff_m _).enorm (Waves.left_square t _).le (Waves.right_square t _).le
  have m:(∑' i,∫⁻ z,‖f i z‖ₑ ∂μ)≠⊤:=by
    letI : MeasurableSpace I:=⊤
    letI : MeasurableSingletonClass I:=⟨fun _=>trivial⟩
    have a:=(k.flip b)
    unfold HS at a h
    rw [←lintegral_count] at a h
    have v:=two_squares (ν:=Measure.count) (f:=fun i=>‖V.adjoint (b i)‖ₑ) (g:=fun i=>‖U (b i)‖ₑ)
      (measurable_of_countable _) (measurable_of_countable _) a h
    rw [lintegral_count] at v
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top e d) ((ENNReal.tsum_le_tsum r).trans v)
  simp_rw [←eq]
  rw [integral_tsum (f:=f) (fun i=>(w.sew μ t _ _).1.aestronglyMeasurable) m]
  exact tsum_congr fun i=>(w.sew μ t _ _).2


end Magnetic

end UV.OpticalMoment
