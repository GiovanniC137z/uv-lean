import UV.MovingSeamMaxFold

/-! A conditional integration rule for the first arm. The endpoint is shared, with normalization by its ground ratio. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping UV.OpticalMoment.Model UV.OpticalMoment.Product
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}

theorem arm_average_m (ht : 0 < T) {F : Duo T → ℝ≥0∞} (m : Measurable F) :
    Measurable (fun v => ∫⁻ u, arm f (v.val T) u * F (u,v) ∂branch ht (v.val T)) := by
  refine average_m (K := branch ht) (observe T)
    (H := fun q => arm f (q.1.val T) q.2 * F (q.2,q.1)) ?_
  exact ((arm_m f ht).comp (((observe T).comp measurable_fst).prodMk measurable_snd)).mul
    (m.comp measurable_swap)

theorem arm_fold (ht : 0 < T) {F : Duo T → ℝ≥0∞} (m : Measurable F) :
    (∫⁻ q, F q ∂(double ht).withDensity (fun q => f.oneWeight q.1*f.oneWeight q.2)) =
    ∫⁻ v, ∫⁻ u, arm f (v.val T) u * F (u,v) ∂branch ht (v.val T)
         ∂f.charged ht := by
  rw [fold_unscaled f ht m,Hopping.Profile.charged,
    lintegral_withDensity_eq_lintegral_mul _ (f.density_m ht).ennreal_ofReal (arm_average_m f ht m)]
  apply lintegral_congr_ae
  filter_upwards [interior ht T] with v hv
  dsimp only [Pi.mul_apply]
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro u
  have h : ENNReal.ofReal (f.density v) = f.oneWeight v * radiusWeight f (v.val T) :=
    ENNReal.ofReal_mul (f.endWeight_nn ht _)
  rw [h,arm,←mul_assoc,mul_assoc (f.oneWeight v),ENNReal.mul_div_cancel
    (radius_pos f hv) ENNReal.ofReal_ne_top,mul_comm (f.oneWeight v)]

end UV.MovingChargedDepth.Maximal
