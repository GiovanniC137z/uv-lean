import UV.ClosedFinishMarks
import UV.NeutralTipWilsonVacuum

/-! Spacetime Maxwell covariance. For each nonzero momentum p the
dimensionless Cauchy frequency ν corresponds to physical frequency
ν|p|. The Fourier feature already contains the equal-time normalization
1/√(2V|p|). The frequency integration restores the mixed-time factor. -/
noncomputable section
namespace UV.SeamResummed
open UV.OpticalPairVolume UV.ClosedReturn UV.RevisionSpectrum UV.MarkedRoot.OrderedAction
open UV.NeutralTipMaxwell UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology Asymptotics

open private mode_measurable chord_square_summable from UV.NeutralTipWilsonVacuum
open private cosine_full from UV.ClosedReturnFrequency

def frequencyLaw := (volume : Measure ℝ).withDensity fun ν => ENNReal.ofReal ((ν^2+1)⁻¹/π)

instance : IsProbabilityMeasure frequencyLaw := by
  have h := (continueCauchy_integrable one_pos).div_const π
  have eq := cosine_full one_pos 0
  simp only [one_pow,div_one,mul_zero,cos_zero,one_mul,abs_zero,exp_zero,mul_one] at eq h
  constructor
  rw [frequencyLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal h (.of_forall fun _ => by positivity),
    integral_div,eq,div_self pi_ne_zero,ENNReal.ofReal_one]

theorem frequency_law_correlation (p t:ℝ) :
    (∫ ν:ℝ,cos (ν*(p*t)) ∂frequencyLaw) = exp (-|p*t|) := by
  rw [frequencyLaw,integral_withDensity_eq_integral_toReal_smul (by fun_prop) (.of_forall fun _=> ENNReal.ofReal_lt_top)]
  have e := cosine_full one_pos (p*t)
  simp only [one_pow,div_one,neg_mul,one_mul] at e
  rw [←mul_div_cancel_left₀ (exp _) pi_ne_zero,←e,←integral_div]
  apply integral_congr_ae
  apply ae_of_all
  intro ν
  dsimp only
  rw [smul_eq_mul,ENNReal.toReal_ofReal (by positivity)]
  ring

abbrev CurrentSpace := Lp MaxwellModes 2 frequencyLaw
abbrev Visit := ℝ × ℝ × Spatial × Spatial

variable {d:ℝ}
private def oneMode (d : ℝ) (p:Visit) (ν:ℝ) (k:OrderedHopWinding) : SpatialFiber :=
  if h:p.2.1∈Ioc (0:ℝ) 1 then
    Complex.exp ((ν*‖orderedTorusMomentum (fun _=>d) k‖*p.1:ℝ)*Complex.I) •
      chordMode (fun _ => d) ((2*π/d)^3) (⟨p.2.1,h.1⟩,p.2.2.1,sqrt p.2.1 • p.2.2.2) k
  else 0

private theorem mode_sum (hd : 0<d) (p:Visit) (ν:ℝ) :
    Summable (fun k => ‖oneMode d p ν k‖^2) := by
  by_cases h:p.2.1∈Ioc (0:ℝ) 1
  · simp only [oneMode,dif_pos h,norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul]
    exact chord_square_summable hd (fun _ => le_rfl) (by positivity) _
  simp [oneMode,h]
  exact summable_zero

private def fourierPoint (hd : 0<d) (p:Visit) (ν:ℝ) : MaxwellModes :=
  ⟨oneMode d p ν,memℓp_gen (by simpa using mode_sum hd p ν)⟩

private theorem point_square (hd : 0<d) (p:Visit) (ν:ℝ) :
    ‖fourierPoint hd p ν‖^2 = 2*cubicChord d (p.2.1,p.2.2.2) := by
  have a := lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (fourierPoint hd p ν)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at a
  rw [a]
  change (∑' k, ‖oneMode d p ν k‖^2) = 2*heatChord d ((2*π/d)^3) p.2.1 p.2.2.2
  by_cases h:p.2.1∈Ioc (0:ℝ) 1
  · simp only [oneMode,dif_pos h,norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul,heatChord,if_pos h]
    have b := chord_feature_variance hd (δ:=fun _=>d) (fun _ => le_rfl)
      (by positivity : 0<(2*π/d)^3) (⟨p.2.1,h.1⟩,p.2.2.1,sqrt p.2.1 • p.2.2.2)
    rw [←b,mul_div_cancel₀ _ (by norm_num: (2:ℝ)≠0)]
    have c := lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (chordFeature hd (δ:=fun _=>d)
      (fun _ => le_rfl) (by positivity : 0<(2*π/d)^3) (⟨p.2.1,h.1⟩,p.2.2.1,sqrt p.2.1 • p.2.2.2))
    simp only [ENNReal.toReal_ofNat,Real.rpow_two] at c
    exact c.symm
  simp [heatChord,h,oneMode]

private theorem measurable_mode (d : ℝ) (k:OrderedHopWinding) :
    Measurable (fun p:Visit × ℝ => oneMode d p.1 p.2 k) := by
  let H := {p:Visit × ℝ|p.1.2.1∈Ioc (0:ℝ) 1}
  have m : MeasurableSet H := measurable_fst.snd.fst measurableSet_Ioc
  letI : ∀ p,Decidable (p∈H) := fun p => inferInstanceAs (Decidable (p.1.2.1∈Ioc (0:ℝ) 1))
  let j : H→ChordSlot := fun q => (⟨q.val.1.2.1,q.property.1⟩,q.val.1.2.2.1,
    sqrt q.val.1.2.1 • q.val.1.2.2.2)
  have mj : Measurable j := by unfold j;fun_prop
  have mf : Measurable (fun q:H => Complex.exp ((q.val.2*‖orderedTorusMomentum (fun _=>d) k‖*q.val.1.1:ℝ)*Complex.I) •
      chordMode (fun _ => d) ((2*π/d)^3) (j q) k) :=
    Measurable.smul (by fun_prop) ((mode_measurable _ _ k).comp mj)
  exact mf.dite (measurable_const (a:=(0:SpatialFiber))) m

private theorem measurable_feature (hd:0<d) :
    StronglyMeasurable (fun p:Visit × ℝ => fourierPoint hd p.1 p.2) := by
  classical
  let f (S:Finset OrderedHopWinding) (p:Visit × ℝ) := ∑ k∈S,lp.single 2 k (oneMode d p.1 p.2 k)
  apply stronglyMeasurable_of_tendsto (atTop : Filter (Finset OrderedHopWinding)) (f:=f)
  · intro S
    have h := Finset.stronglyMeasurable_sum S fun k _ =>
      (lp.singleContinuousLinearMap ℂ (fun _ : OrderedHopWinding => SpatialFiber) 2 k).continuous.comp_stronglyMeasurable
      (measurable_mode d k).stronglyMeasurable
    convert h using 1
    funext t
    simp only [f,Finset.sum_apply,lp.singleContinuousLinearMap_apply]
  · exact tendsto_pi_nhds.mpr fun t => lp.hasSum_single ENNReal.ofNat_ne_top (fourierPoint hd t.1 t.2)

private theorem feature_lp (hd:0<d) (p:Visit) : MemLp (fourierPoint hd p) 2 frequencyLaw := by
  apply (memLp_two_iff_integrable_sq_norm
    ((measurable_feature hd).comp_measurable (measurable_prodMk_left (x:=p))).aestronglyMeasurable).mpr
  change Integrable (fun ν=>‖fourierPoint hd p ν‖^2) frequencyLaw
  simp_rw [point_square]
  exact integrable_const _

def slabCurrent (hd:0<d) (p:Visit) : CurrentSpace := (feature_lp hd p).toLp _

private theorem current_norm_sq (v:CurrentSpace) :
    ‖v‖^2 = ∫ ν,‖v ν‖^2 ∂frequencyLaw := by
  have hi := L2.integrable_inner (𝕜 := ℂ) v v
  have he := congrArg RCLike.re (L2.inner_def (𝕜 := ℂ) v v)
  rw [← integral_re hi] at he
  simpa only [← norm_sq_eq_re_inner] using he

theorem current_chord (hd:0<d) (p:Visit) :
    ‖slabCurrent hd p‖^2/2=cubicChord d (p.2.1,p.2.2.2) := by
  rw [current_norm_sq]
  have eq : ∀ᵐ ν ∂frequencyLaw,‖slabCurrent hd p ν‖^2=2*cubicChord d (p.2.1,p.2.2.2) := by
    filter_upwards [(feature_lp hd p).coeFn_toLp] with ν h
    rw [slabCurrent,h,point_square]
  rw [integral_congr_ae eq]
  simp

end UV.SeamResummed
