import UV.OpticalEndpointBundleHolder

/-! Arbitrary Hilbert–Schmidt kernels over an s-finite measure, with no frame assumption. An absolute convolution is bounded in the same squared norm. -/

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

structure SquareEdge (μ:Measure Z) where
  K:Z × Z→ℂ
  m:Measurable K
  D:ℝ≥0∞
  h:(∫⁻ x,‖K x‖ₑ^2 ∂μ.prod μ)≤D^2
  finite:D≠⊤

namespace SquareEdge

def sewAbs (μ:Measure Z) (F G:Z × Z→ℝ≥0∞) (z:Z × Z) :=
  ∫⁻ x,F (z.1,x)*G (x,z.2) ∂μ

variable {F G:Z × Z→ℝ≥0∞} (a:Measurable F) (b:Measurable G)
include a b

theorem sewAbs_m : Measurable (sewAbs μ F G) :=
  Measurable.lintegral_prod_right' (f:=fun p:(Z × Z) × Z=>F (p.1.1,p.2)*G (p.2,p.1.2))
    ((a.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (b.comp (measurable_snd.prodMk measurable_fst.snd)))

theorem sewAbs_sq {L R:ℝ≥0∞} (f:(∫⁻ z,F z^2 ∂μ.prod μ)≤L^2)
    (g:(∫⁻ z,G z^2 ∂μ.prod μ)≤R^2) :
    (∫⁻ z,sewAbs μ F G z^2 ∂μ.prod μ)≤(L*R)^2 := by
  let u (x:Z):=∫⁻ y,F (x,y)^2 ∂μ
  let v (y:Z):=∫⁻ x,G (x,y)^2 ∂μ
  have l:Measurable u:=(a.pow_const (2:ℕ)).lintegral_prod_right'
  have r:Measurable v:=((b.comp measurable_swap).pow_const (2:ℕ)).lintegral_prod_right'
  have root (x:ℝ≥0∞) : (x^((2:ℝ)⁻¹))^2=x := by
    simpa using ENNReal.rpow_inv_natCast_pow (n:=2) (by decide) x
  have step (z:Z × Z) : sewAbs μ F G z^2≤u z.1*v z.2 := by
    have k:=two_squares (ν:=μ) (f:=fun x=>F (z.1,x)) (g:=fun x=>G (x,z.2))
      (a.comp measurable_prodMk_left) (b.comp measurable_prodMk_right)
      (root (u z.1)).symm.le (root (v z.2)).symm.le
    exact (pow_le_pow_left' k 2).trans_eq (by rw [mul_pow,root,root])
  have i:(∫⁻ x,u x ∂μ)≤L^2:=by
    rwa [lintegral_prod _ (a.pow_const (2:ℕ)).aemeasurable] at f
  have j:(∫⁻ y,v y ∂μ)≤R^2:=by
    rw [lintegral_prod _ (b.pow_const (2:ℕ)).aemeasurable] at g
    exact (lintegral_lintegral_swap (f:=fun y x=>G (x,y)^2)
      ((b.comp measurable_swap).pow_const (2:ℕ)).aemeasurable).le.trans g
  refine (lintegral_mono step).trans ?_
  rw [lintegral_prod_mul l.aemeasurable r.aemeasurable,mul_pow]
  exact mul_le_mul' i j
end SquareEdge

end Magnetic

end UV.OpticalMoment
