import UV.LocalNormalRegion
import UV.LocalNormalSublinear

/-! The unit-width squared Hilbert–Schmidt constants for both scalar and gradient hops are finite. The spatial integral has its exact three-dimensional scaling. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
namespace Jet
variable (j : Jet)

def l2 (w:ℝ):ℝ:=∫ z:S,(j.K z (w^2))^2
theorem l2_nn (w:ℝ):0≤j.l2 w:=integral_nonneg fun _=>sq_nonneg _

theorem squared {w:ℝ} (p:0<w):Integrable (fun z=>j.K z (w^2)^2):=by
  let B:=H 4*(1+(w^2)⁻¹)^4*(1+w^2)^(4+1)
  have h:0≤B:=by have :=Hpos 4;unfold B;positivity
  have i:Integrable (fun z:S=>weight 4 ‖z‖):=
    w_integrable (by norm_num [Spatial,finrank_euclideanSpace])
  refine (i.const_mul (B^2)).mono'
    ((j.measurable_K measurable_id measurable_const).pow_const _).aestronglyMeasurable ?_
  filter_upwards with z
  have e:(1+‖z‖)^4*‖j.K z (w^2)‖≤B:=(mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (norm_nonneg (deriv (j.K z) (w^2)))) (by positivity)).trans
    (j.spatial _ _ (by positivity))
  have b:‖j.K z (w^2)‖≤B:=(le_mul_of_one_le_left (norm_nonneg _)
    (one_le_pow₀ (by simp:1≤1+‖z‖) (n:=4))).trans e
  rw [weight,←div_eq_mul_inv,le_div_iff₀ (by positivity),norm_pow,sq,sq B, mul_assoc,
    mul_comm ‖j.K z (w^2)‖ ((1+‖z‖)^4)]
  exact mul_le_mul b e (by positivity) h

theorem self_scalar {w:ℝ} (p:0<w) (z:S):
    Jet.scalar.K (w • z) (w^2)=w⁻¹^3*Jet.scalar.K z (1^2):=by
  rw [physical p,physical zero_lt_one,twoBandDisplacementDensity,twoBandDisplacementDensity,
    norm_smul,Real.norm_of_nonneg p.le,mul_pow,one_pow,mul_one,mul_one,
    Real.mul_rpow (by positivity:0≤4*π) (sq_nonneg _)]
  have e:(w^2)^(3/2:ℝ)=w^3:=by
    rw [←Real.rpow_natCast w 2,←Real.rpow_mul p.le,
      show ((2:ℕ):ℝ)*(3/2:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  rw [e,show (4*w^2)⁻¹*(w^2*‖z‖^2)=4⁻¹*‖z‖^2 by field_simp,mul_inv,inv_pow]
  ring

end Jet
end UV.LocalNormal
