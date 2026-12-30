import UV.MovingSeamMaxReference

/-! A one-sided comparison of the actual charged pair measure to the neutral pair. It keeps both ground ratios and drops only the nonpositive exponential of the centrifugal penalty. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ExpandedNeutralRadial
open scoped ComplexInnerProductSpace
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}
variable {t : ℝ}

def tiltFactor (a : Hopping.Free j) (t : ℝ) := exp (t * (a.e - energy))

theorem tiltFactor_pos (a : Hopping.Free j) (t : ℝ) : 0 < tiltFactor a t := exp_pos _

theorem tiltFactor_one (a : Hopping.Free j) (T : ℝ) :
    Tendsto (fun m => tiltFactor a (tick T m)) atTop (𝓝 1) := by
  simpa only [tiltFactor,Function.comp_def,zero_mul,exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp ((tick_zero T).mul_const (a.e-energy))

theorem density_le (ht : 0 < t) (p : RadialHistory t) :
    f.density p ≤ tiltFactor a t * (f.f (p.val 0) * f.f (p.val t)) := by
  have e : 0 ≤ penalty j p := ge_of_tendsto (amount_limit ht j p)
    (Eventually.of_forall (fun n => amount_nn ht j n p))
  have h := mul_le_of_le_one_left (f.cap (p.val 0)).1 (exp_le_one_iff.mpr (neg_nonpos.mpr e))
  rw [Hopping.Profile.density,Hopping.Profile.endWeight,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (exp_nonneg _)) (f.cap _).1

theorem compare_edge (ht : 0 < t) {H : ℝ × ℝ → ℝ} (hH : Small H) (hn : ∀ q, 0 ≤ H q) :
    (∫ q, H q ∂edgeLaw f ht) ≤
      tiltFactor a t * ∫ q, f.f q.1*f.f q.2*H q ∂neutralGroundPairLaw t := by
  letI := neutral_continuous_radial_probability ht
  have he : Measurable (fun p : RadialHistory t => (p.val 0,p.val t)) := (observe _).prodMk (observe _)
  have hx : Small (fun q : ℝ × ℝ => f.f q.1 * f.f q.2 * H q) :=
    (((ratio_small f).comp measurable_fst).mul ((ratio_small f).comp measurable_snd)).mul hH
  rw [edgeLaw,integral_map he.aemeasurable hH.m.aestronglyMeasurable,Hopping.Profile.charged,
    integral_withDensity_eq_integral_toReal_smul (f.density_m ht).ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),
    ←neutral_edge ht,integral_map he.aemeasurable hx.m.aestronglyMeasurable,←integral_const_mul]
  simp only [ENNReal.toReal_ofReal (f.density_nn ht _),smul_eq_mul]
  apply integral_mono_of_nonneg
    (ae_of_all _ (fun p => mul_nonneg (f.density_nn ht p) (hn _)))
    (((hx.comp he).integrable _).const_mul _)
  exact ae_of_all _ fun p => (mul_le_mul_of_nonneg_right (density_le f ht p) (hn _)).trans_eq
    (mul_assoc _ _ _)

theorem charged_marginal (h : ℝ → ℝ) :
    (∫ r, h r ∂f.marginalLaw) = ∫ r, f.f r ^ 2 * h r ∂law := by
  rw [Hopping.Profile.marginalLaw,integral_withDensity_eq_integral_toReal_smul
    (f.m.ennreal_ofReal.mul f.m.ennreal_ofReal) (ae_of_all _ (fun _ =>
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))]
  simp only [smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (f.cap _).1,sq]

end UV.MovingChargedDepth.Maximal
