import UV.HeatLinkGaussianShift
import UV.HeatLinkMaxwellCovariance

/-! Smooth transverse background translations before harmonic readout. The
real parameter shifts the common boundary Gaussian coordinates. -/

noncomputable section
open MeasureTheory Real Filter Set UV.SectorPlane UV.NextCurvatureLaw
open UV.ContinueCurvatureGaussian UV.ResumeCurvatureDistributions UV.ResumeCurvatureSmooth UV.ResumeCurvatureRawIdentity
open UV.ExtendCurvaturePotential
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped Topology ENNReal RealInnerProductSpace
namespace UV.HeatLinkMaxwell

def translateSample (φ : Fin 4 → SchwartzTest) (t : ℝ) (X : Sample) (i : ModeSlot 4) :=
  X i+t*probeWeight φ i

def shiftWeight (φ : Fin 4 → SchwartzTest) (t : ℝ) (X : Sample) :=
  exp (2*t*photonProbe φ X-t^2*shiftNorm (probeWeight φ))

theorem smooth_shift_law (φ : Fin 4 → SchwartzTest) (t : ℝ) :
    (commonGaussian 4).map (translateSample φ t)=
      (commonGaussian 4).withDensity (fun X => ENNReal.ofReal (shiftWeight φ t X)) := by
  let h := fun i => t*probeWeight φ i
  have h2 : Summable (fun i => h i^2) := by simpa only [h,mul_pow] using (weight_squares φ).mul_left (t^2)
  have hh : ∀ᵐ X ∂commonGaussian 4, Tendsto (fun R : ℝ => finiteLinear (readoutSlots R) h X) atTop
      (𝓝 (t*photonProbe φ X)) := by
    filter_upwards [probe_cutoff_limit φ] with X hx
    simpa only [finiteLinear,h,mul_assoc,Finset.mul_sum] using hx.const_mul t
  have hs := gaussian_translation h h2 _ ((probe_measurable φ).const_mul t) hh
  have he : shiftNorm h=t^2*shiftNorm (probeWeight φ) := by
    simp only [shiftNorm,h,mul_pow,tsum_mul_left]
  simpa only [translateSample,h,shiftWeight,shiftDensity,he,mul_assoc] using hs

theorem raw_shift_mode (φ : Fin 4 → SchwartzTest) (t : ℝ) (k : MeanZeroMode) (u : UnitVector OSFourSpace)
    (X : Sample) : rawCoefficient k u (translateSample φ t X) =
      rawCoefficient k u X+t*⟪u.val,boundaryVector k (probeWeight φ)⟫ := by
  rw [←polarization_mode]
  simp only [translateSample,rawCoefficient,compressedGaussianPhoton,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- Each shift is twice the transverse Maxwell covariance applied to the test
current, in the project's half-variance Gaussian coordinates. -/
theorem shift_mode_covariance (φ : Fin 4 → SchwartzTest) (k : MeanZeroMode) (u : UnitVector OSFourSpace) :
    rawCoefficient k u (probeWeight φ) =
      2*∑ c, modeTestPair k (φ c)*(WilsonPhotonPolarizations.mk u (osAxis c)).maxwell (fun _ => 1) (phaseVector k) := by
  simp only [rawCoefficient,compressedGaussianPhoton,probeWeight,slot,if_true,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [←compressed_maxwell_gram,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  linear_combination (modeTestPair k (φ c) * compressedMaxwellWeight (fun _ => 1) (phaseVector k) u i *
    compressedMaxwellWeight (fun _ => 1) (phaseVector k) (osAxis c) i)*h

theorem readout_shift (φ : Fin 4 → SchwartzTest) (t : ℝ) : ∀ᵐ X ∂commonGaussian 4,
    ∀ r k (u : UnitVector OSFourSpace), readCoefficient r k u (translateSample φ t X)=
      readCoefficient r k u X+t*exp (-r*latticeFrequency k)*⟪u.val,boundaryVector k (probeWeight φ)⟫ := by
  have hme : Measurable (translateSample φ t) := measurable_pi_lambda _ fun i => (measurable_pi_apply i).add_const _
  have hreg : ∀ᵐ Z ∂(commonGaussian 4).map (translateSample φ t), Z∈regularSet := by
    rw [smooth_shift_law]
    exact (withDensity_absolutelyContinuous _ _).ae_le regular_ae
  filter_upwards [regular_ae,(ae_map_iff hme.aemeasurable regular_meas).mp hreg] with X hx htx
  change translateSample φ t X ∈ regularSet at htx
  intro r k u
  simp only [readCoefficient,sample,if_pos hx,if_pos htx,raw_shift_mode]
  ring

theorem shift_weight_measurable (φ : Fin 4 → SchwartzTest) (t : ℝ) : Measurable (shiftWeight φ t) := by
  unfold shiftWeight
  exact continuous_exp.measurable.comp (((probe_measurable φ).const_mul _).sub_const _)

theorem joint_shift_integral {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    (φ : Fin 4 → SchwartzTest) (t : ℝ) {a : Y × Sample → ℂ}
    (ha : AEStronglyMeasurable a (μ.prod (commonGaussian 4))) :
    (∫ z, a (z.1,translateSample φ t z.2) ∂μ.prod (commonGaussian 4)) =
      ∫ z, (shiftWeight φ t z.2:ℂ)*a z ∂μ.prod (commonGaussian 4) := by
  let P := commonGaussian 4
  let T := Prod.map (id : Y → Y) (translateSample φ t)
  let D := fun z : Y × Sample => ENNReal.ofReal (shiftWeight φ t z.2)
  have hme : Measurable (translateSample φ t) := measurable_pi_lambda _ fun i => (measurable_pi_apply i).add_const _
  have hT : Measurable T := measurable_id.prodMap hme
  have hD : Measurable D := (shift_weight_measurable φ t).ennreal_ofReal.comp measurable_snd
  have hm : (μ.prod P).map T=(μ.prod P).withDensity D := by
    change (μ.prod P).map (Prod.map id _) = _
    rw [← Measure.map_prod_map _ _ measurable_id hme, Measure.map_id]
    rw [show P.map (translateSample φ t) = _ from smooth_shift_law φ t,prod_withDensity_right]
    exact (shift_weight_measurable φ t).ennreal_ofReal
  have ham : AEStronglyMeasurable a ((μ.prod P).map T) := by
    rw [hm]; exact ha.mono_ac (withDensity_absolutelyContinuous _ _)
  calc
    _ = ∫ z, a z ∂(μ.prod P).map T := (integral_map hT.aemeasurable ham).symm
    _ = _ := by
      rw [hm,integral_withDensity_eq_integral_toReal_smul hD (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        change (ENNReal.ofReal (shiftWeight φ t z.2)).toReal • a z = _
        rw [ENNReal.toReal_ofReal (show 0≤shiftWeight φ t z.2 from (exp_pos _).le),Complex.real_smul]

end UV.HeatLinkMaxwell
