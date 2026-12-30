import UV.MovingSeamMaxBase

/-! Fold an arbitrary joint test over the two half-paths at the common radius. -/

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

open private UV.OpticalPairVolume.prepared_weight_measure from UV.NeutralTipGroundKernel

theorem interior (ht : 0 < T) (t : ℝ) :
    ∀ᵐ p ∂neutralContinuousRadialLaw ht, p.val t ∈ Ioo (0:ℝ) 1 := by
  have h : ∀ᵐ r ∂(neutralContinuousRadialLaw ht).map (fun p => p.val t), r ∈ Ioo (0:ℝ) 1 := by
    rw [neutral_continuous_radial_marginal ht t,UV.OpticalPairVolume.prepared_weight_measure]
    exact (withDensity_absolutelyContinuous _ _).ae_le radial_in
  exact ae_of_ae_map (observe t).aemeasurable h

def radiusWeight (r : ℝ) := ENNReal.ofReal (f.f r)

theorem radius_pos (hr : r ∈ Ioo (0:ℝ) 1) : radiusWeight f r ≠ 0 := by
  apply (ENNReal.ofReal_pos.mpr _).ne'
  exact pos_of_mul_pos_right (show 0 < unitWave r*f.f r by rw [f.fits _ hr]; exact a.pos _ hr)
    (wave_pos hr).le

def arm (r : ℝ) (u : RadialHistory T) := f.oneWeight u / radiusWeight f r

theorem arm_m (ht : 0 < T) :
    Measurable (fun q : ℝ × RadialHistory T => arm f q.1 q.2) :=
  ((f.one_m ht).comp measurable_snd).div (f.m.ennreal_ofReal.comp measurable_fst)

theorem neutral_fold (ht : 0 < T) {F : Duo T → ℝ≥0∞} (m : Measurable F) :
    (∫⁻ q, F q ∂double ht) =
    ∫⁻ v, ∫⁻ u, F (u,v) ∂branch ht (v.val T) ∂neutralContinuousRadialLaw ht := by
  let L (x : ℝ × RadialHistory T) := ∫⁻ u, F (u,x.2) ∂branch ht x.1
  have a : Measurable L :=
    average_m (K:=branch ht) (g:=Prod.fst) measurable_fst
      (H:=fun w => F (w.2,w.1.2)) (m.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  rw [double,Measure.lintegral_bind (branch ht ×ₖ branch ht).aemeasurable m.aemeasurable]
  have e := Hopping.Profile.distribute ht a
  dsimp only [L] at e
  rw [←e]
  apply lintegral_congr
  intro r
  rw [Kernel.prod_apply]
  exact lintegral_prod_symm F m.aemeasurable

theorem fold_unscaled (ht : 0 < T) {F : Duo T → ℝ≥0∞} (m : Measurable F) :
    (∫⁻ q, F q ∂(double ht).withDensity (fun q => f.oneWeight q.1*f.oneWeight q.2)) =
    ∫⁻ v, ∫⁻ u, f.oneWeight u*f.oneWeight v*F (u,v) ∂branch ht (v.val T)
         ∂neutralContinuousRadialLaw ht := by
  have h : Measurable (fun q : Duo T => f.oneWeight q.1*f.oneWeight q.2) :=
    ((f.one_m ht).comp measurable_fst).mul ((f.one_m ht).comp measurable_snd)
  rw [lintegral_withDensity_eq_lintegral_mul _ h m]
  exact neutral_fold ht (h.mul m)

end UV.MovingChargedDepth.Maximal
