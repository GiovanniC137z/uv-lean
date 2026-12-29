import UV.OpticalEndpointArbitraryCost
import UV.OpticalEndpointArbitraryBackground

/-! Pointwise rows of a spacetime or spatial integral operator. These square estimates allow the basis in a magnetic fibre to be chosen independently of the connection. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace Magnetic


open SlabKernel AllStrength
variable {X:Type} [MeasurableSpace X] (μ:Measure X)

theorem norm_mass (f:Lp ℂ 2 μ) : ‖f‖^2=∫ x,‖f x‖^2 ∂μ := by
  have h:=congrArg RCLike.re (L2.inner_def (𝕜:=ℂ) f f)
  rw [←integral_re (L2.integrable_inner (𝕜:=ℂ) f f)] at h
  simpa only [←norm_sq_eq_re_inner] using h

variable [IsFiniteMeasure μ] (F:Bounded X)

theorem row_mass (x:X) : ‖SlabKernel.row μ F x‖^2=∫ y,‖F.val x y‖^2 ∂μ := by
  rw [norm_mass]
  apply integral_congr_ae
  filter_upwards [row_coe μ F x] with y h
  rw [h,Complex.norm_conj]

theorem read_sq (x:X) (f:Lp ℂ 2 μ) :
    ‖(output μ F f).val x‖^2≤ (∫ y,‖F.val x y‖^2 ∂μ)*‖f‖^2 := by
  rw [←row_mass,←mul_pow]
  rw [show (output μ F f).val x=⟪SlabKernel.row μ F x,f⟫ from (row_pair μ F x f).symm]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

theorem square_int :
    Integrable (fun p:X × X=>‖F.val p.1 p.2‖^2) (μ.prod μ):=by
  apply Integrable.of_bound (F.measurable.norm.pow_const 2).aestronglyMeasurable (F.bound^2)
  exact ae_of_all _ fun p=>by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (F.bounded _ _) 2

theorem square_op (f:Lp ℂ 2 μ) : ‖operator μ F f‖^2≤squareCost μ F*‖f‖^2 := by
  rw [norm_mass,squareCost,integral_prod _ (square_int μ F),←integral_mul_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun _=>sq_nonneg _)
    ((square_int μ F).integral_prod_left.mul_const _) ?_
  filter_upwards [(output μ F f).rep μ] with x h
  rw [output_vec] at h
  rw [h]
  exact read_sq μ F x f

omit [IsFiniteMeasure μ] in
theorem square_nn : 0≤squareCost μ F := integral_nonneg (fun _=>sq_nonneg _)


end Magnetic

end UV.OpticalMoment
