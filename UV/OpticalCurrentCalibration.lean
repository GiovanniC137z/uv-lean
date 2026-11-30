import UV.OpticalCurrentAtom
import UV.OpticalVolumeHeatLaw

/-! The calibrated hopping width and the common r⁴-weighted radial
overlap in the optical current test. -/
noncomputable section
namespace UV.OpticalCurrentCone
open Real MeasureTheory Set UV.SectorPlane
open scoped Topology ENNReal

abbrev interior : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)

def radialOverlap (φ χ : ℝ→ℝ) := interior.withDensity (fun r => ENNReal.ofReal (r^4*φ r*χ r))

/-- An extension away from the support of the radial preparation. -/
def calibratedWidth (κ r : ℝ) := if 0<r then κ*(min r 1)^((2:ℝ)/3) else κ

theorem width_measurable (κ : ℝ) : Measurable (calibratedWidth κ) := by
  exact (show Measurable (fun r : ℝ => κ*(min r 1)^((2:ℝ)/3)) by fun_prop).ite (measurableSet_Ioi (a:=(0:ℝ))) measurable_const

theorem width_pos {κ : ℝ} (hκ : 0<κ) (r : ℝ) : 0<calibratedWidth κ r := by
  unfold calibratedWidth
  split_ifs with h
  · exact mul_pos hκ (rpow_pos_of_pos (lt_min h zero_lt_one) _)
  · exact hκ

theorem width_upper {κ : ℝ} (hκ : 0<κ) (r : ℝ) : calibratedWidth κ r≤κ := by
  unfold calibratedWidth
  split_ifs with h
  · exact mul_le_of_le_one_right hκ.le (rpow_le_one (le_min h.le zero_le_one) (min_le_right ..) (by norm_num))
  · rfl

private theorem width_measure {κ r : ℝ} (hκ : 0<κ) (hr : 0<r) (below : r≤1) :
    orderedHopGaussianMass (calibratedWidth κ r/2) = (2*π/κ)^((3:ℝ)/2)/r := by
  have eq : π / ((κ*r^((2:ℝ)/3))/2)=(2*π/κ)/(r^((2:ℝ)/3)) := by ring
  rw [orderedHopGaussianMass,calibratedWidth,if_pos hr,min_eq_left below,eq,div_rpow (by positivity) (rpow_nonneg hr.le _),
    ←rpow_mul hr.le,show (2:ℝ)/3*(3/2)=1 by norm_num,rpow_one]

/-- The radial overlap of a bounded positive initial function and any
positive final state of finite quartic norm has finite nonzero mass and
integrates the precise heat-volume cost at the spinor calibration. -/
theorem calibrated_overlap {φ χ : ℝ→ℝ} (hφ : Measurable φ) (hχ : Measurable χ)
    (positive : ∀ r∈Ioo (0:ℝ) 1,0<φ r ∧ 0<χ r) {C : ℝ}
    (bounded : ∀ r∈Ioo (0:ℝ) 1,φ r≤C) (normχ : Integrable (fun r => r^4*χ r^2) interior)
    {κ : ℝ} (hκ : 0<κ) :
    IsFiniteMeasure (radialOverlap φ χ) ∧ radialOverlap φ χ univ≠0 ∧
      Integrable (fun r => orderedHopGaussianMass (calibratedWidth κ r/2)) (radialOverlap φ χ) := by
  let w := fun r => r^4*φ r*χ r
  let b := fun r => (r^4*χ r^2+C^2)/2
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hb : Integrable b interior := (normχ.add (integrable_const _)).div_const _
  have inside := ae_restrict_mem (μ:=(volume : Measure ℝ)) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))
  have bd (r : ℝ) (hr : r∈Ioo (0:ℝ) 1) : 0<w r ∧ w r≤b r ∧ r^3*φ r*χ r≤b r := by
    obtain ⟨hp,hq⟩ := positive r hr
    have hpos := hr.1
    have small : r*φ r≤C := (mul_le_of_le_one_left hp.le hr.2.le).trans (bounded r hr)
    have sqr := pow_le_pow_left₀ (mul_nonneg hr.1.le hp.le) small 2
    have last : r^3*φ r*χ r≤b r := by dsimp [b]; nlinarith only [sq_nonneg (r^2*χ r-r*φ r),sqr]
    have low : 0≤r^3*φ r*χ r := by positivity
    change 0<r^4*φ r*χ r ∧ _ ∧ _
    refine ⟨by positivity,?_,last⟩
    change r^4*φ r*χ r≤b r
    nlinarith only [last,mul_le_of_le_one_left low hr.2.le]
  have hi : Integrable w interior := hb.mono' hw.aestronglyMeasurable (inside.mono fun r hr =>
    (Real.norm_of_nonneg (bd r hr).1.le).trans_le (bd r hr).2.1)
  have masspos : 0 < ∫ r,w r ∂interior := by
    apply (integral_pos_iff_support_of_nonneg_ae (inside.mono fun r hr => (bd r hr).1.le) hi).mpr
    have subset : Ioo (0:ℝ) 1 ⊆ Function.support w := fun r hr => (bd r hr).1.ne'
    apply lt_of_lt_of_le _ (measure_mono subset)
    norm_num [interior,Measure.restrict_apply,Real.volume_Ioo]
  have mass : radialOverlap φ χ univ = ENNReal.ofReal (∫ r,w r ∂interior) := by
    rw [radialOverlap,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact (ofReal_integral_eq_lintegral_ofReal hi (inside.mono fun r hr => (bd r hr).1.le)).symm
  refine ⟨⟨mass.trans_lt ENNReal.ofReal_lt_top⟩,mass ▸ (ENNReal.ofReal_pos.mpr masspos).ne',?_⟩
  let A := (2*π/κ)^((3:ℝ)/2)
  have cap : 0≤A := by dsimp [A]; positivity
  have wf : Measurable (fun r => ENNReal.ofReal (w r)) := hw.ennreal_ofReal
  apply (integrable_withDensity_iff_integrable_smul' wf (.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  apply (hb.const_mul A).mono'
  · apply Measurable.aestronglyMeasurable
    apply wf.ennreal_toReal.smul
    have hwid := width_measurable κ
    unfold orderedHopGaussianMass
    fun_prop
  · filter_upwards [inside] with r hr
    have h := bd r hr
    rw [ENNReal.toReal_ofReal h.1.le,smul_eq_mul,width_measure hκ hr.1 hr.2.le,Real.norm_of_nonneg (mul_nonneg h.1.le (div_nonneg cap hr.1.le))]
    change (r^4*φ r*χ r)*(A/r)≤A*b r
    calc _ = A*(r^3*φ r*χ r) := by field_simp [hr.1.ne']
         _ ≤ _ := mul_le_mul_of_nonneg_left h.2.2 cap

/-- The regular neutral radial solution divided by r² has a finite
uniform bound all the way down to the tip. -/
theorem regular_neutral_bound {k r : ℝ} (hk : 0<k) (hr : 0<r) :
    |UV.OpticalPairVolume.neutralEigenfunction k r/r^2| ≤ k^2/3 := by
  let x := k*r
  have hx : 0<x := mul_pos hk hr
  have d (t : ℝ) : HasDerivAt (fun z => sin z-z*cos z) (t*sin t) t := by
    convert (hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (hasDerivAt_cos t)) using 1
    simp
  have prim := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=x) (fun t _ => d t)
    ((continuous_id.mul continuous_sin).intervalIntegrable _ _)
  simp only [sin_zero,zero_mul,sub_zero] at prim
  have h := intervalIntegral.abs_integral_le_integral_abs (μ:=volume) (f:=fun t : ℝ => t*sin t) hx.le
  have major := intervalIntegral.integral_mono_on (μ:=volume) hx.le ((continuous_id.mul continuous_sin).abs.intervalIntegrable _ _)
    ((continuous_id.pow 2).intervalIntegrable _ _) (fun t ht => by
      change |t*sin t| ≤ t^2
      rw [abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_left (by simpa only [abs_of_nonneg ht.1] using (Real.abs_sin_le_abs (x:=t))) ht.1).trans_eq (sq t).symm)
  rw [prim] at h
  simp only [id_eq] at major
  rw [integral_pow] at major
  have n : |sin x-x*cos x| ≤ x^3/3 := by simpa [show (2:ℝ)+1=3 by norm_num] using h.trans major
  unfold UV.OpticalPairVolume.neutralEigenfunction
  rw [sinc_of_ne_zero hx.ne']
  change |(sin x/x-cos x)/r^2|≤_
  rw [show sin x/x-cos x=(sin x-x*cos x)/x by field_simp,abs_div,abs_div,
    abs_of_pos hx,abs_of_pos (sq_pos_of_pos hr),div_le_iff₀ (sq_pos_of_pos hr),div_le_iff₀ hx]
  dsimp [x] at *
  linarith only [n]



/-- The positive regular neutral Dirichlet wave in the original quartic
radial measure. Its unitarized form and first root are fixed upstream. -/
def regularProfile (r : ℝ) := UV.OpticalPairVolume.neutralEigenfunction UV.OpticalPairVolume.neutralFrequency r / r^2

def neutralProfile (r : ℝ) := regularProfile r/sqrt (∫ y,y^4*regularProfile y^2 ∂interior)

theorem neutral_profile_normalized :
    Measurable neutralProfile ∧ (∀ r∈Ioo (0:ℝ) 1,0<neutralProfile r) ∧
      (∃ C, ∀ r∈Ioo (0:ℝ) 1,neutralProfile r≤C) ∧
      Integrable (fun r => r^4*neutralProfile r^2) interior ∧
      (∫ r,r^4*neutralProfile r^2 ∂interior)=1 := by
  let k := UV.OpticalPairVolume.neutralFrequency
  let C := k^2/3
  let W := fun r => r^4*regularProfile r^2
  let N := ∫ r,W r ∂interior
  have eig := UV.OpticalPairVolume.neutral_first_regular_mode
  have hk := pi_pos.trans eig.1.1
  have m : Measurable regularProfile := (UV.OpticalPairVolume.continuous_neutral_eigenfunction k).measurable.div (measurable_id.pow_const _)
  have hp (r : ℝ) (hr : r∈Ioo (0:ℝ) 1) : 0<regularProfile r := div_pos (eig.2.2.2.1 r hr) (sq_pos_of_pos hr.1)
  have sup (r : ℝ) (hr : r∈Ioo (0:ℝ) 1) : regularProfile r≤C := (le_abs_self _).trans (regular_neutral_bound hk hr.1)
  have inside := ae_restrict_mem (μ:=(volume : Measure ℝ)) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))
  have hi : Integrable W interior := by
    apply (integrable_const (C^2)).mono' (show Measurable W by dsimp [W]; fun_prop).aestronglyMeasurable
    filter_upwards [inside] with r hr
    dsimp only [W]
    rw [Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)).trans
      (pow_le_pow_left₀ (hp r hr).le (sup r hr) 2)
  have pos : 0<N := by
    apply (integral_pos_iff_support_of_nonneg (fun r => show 0≤r^4*regularProfile r^2 by positivity) hi).mpr
    have sub : Ioo (0:ℝ) 1 ⊆ Function.support W := fun r hr => (mul_pos (pow_pos hr.1 _) (sq_pos_of_pos (hp _ hr))).ne'
    exact (show 0 < interior (Ioo 0 1) by norm_num [interior,Real.volume_Ioo]).trans_le (measure_mono sub)
  have e : (fun r => r^4*neutralProfile r^2) = fun r => W r/N := by
    funext r
    change r^4*(regularProfile r/sqrt N)^2=W r/N
    rw [div_pow,sq_sqrt pos.le]
    dsimp [W]; ring
  refine ⟨m.div_const _,fun r hr => div_pos (hp r hr) (sqrt_pos.mpr pos),⟨C/sqrt N,fun r hr =>
    div_le_div_of_nonneg_right (sup r hr) (sqrt_nonneg _)⟩,e ▸ hi.div_const _,?_⟩
  rw [e,integral_div]
  exact div_self pos.ne'

/-- At zero angular shift the positive eigenfunction, both radial slots,
the harmonic width and the complete spin projection are all explicit.
The ground-channel energy in this case is exactly twice the onsite mass. -/
theorem calibrated_neutral_atom {κ m v : ℝ} (hκ : 0<κ) (hm : 0<m) (hv : v≠0)
    (u : UnitVector Three) (P : Three) (trans : inner ℝ P u.val=0) :
    let μ := radialOverlap neutralProfile neutralProfile
    let τ := calibratedWidth κ
    let a := fun r => sqrt (τ r)
    let W := fun k => transitionSquare (projected μ a τ v u P k)
    let total := (∫ k,W k)/(2*π)^3
    let ρ := ENNReal.ofReal total • Measure.dirac (2*m)
    Integrable W ∧ 0 < W 0 ∧ 0 < total ∧ 0<ρ {2*m} ∧ (2*m<‖P‖ → 0<ρ (Iio ‖P‖)) ∧
      (∀ t : ℝ, (∫ y,exp (-t*y) ∂ρ) = total * exp (-(2*m)*t)) ∧
      (∀ t : ℝ, 0<total*exp (-(2*m)*t)) ∧ (0<2*m) := by
  intro μ τ a W total ρ
  obtain ⟨hφ,hp,⟨C,hc⟩,hi,_⟩ := neutral_profile_normalized
  obtain ⟨fin,mass,moment⟩ := calibrated_overlap hφ hφ (fun r hr => ⟨hp r hr,hp r hr⟩) hc hi hκ
  letI : IsFiniteMeasure μ := fin
  have ht : Measurable τ := width_measurable _
  have ha : Measurable a := continuous_sqrt.measurable.comp ht
  have tp : ∀ r,0<τ r := width_pos hκ
  have H := projected_spectral_atom μ mass ha ht (fun _ => sqrt_nonneg _) tp moment hv u P trans m 0 0
  simp only [add_zero,sub_zero] at H
  exact ⟨continuum_atom_integrable μ ha ht (fun _ => sqrt_nonneg _) tp moment v u P,
    (positive_projected_band μ mass ha ht (fun _ => sqrt_nonneg _) (fun r => (tp r).le) hv u P trans).1,
    H.1,H.2.1,H.2.2.1,fun t => (H.2.2.2 t).trans (by rw [show -t*(2*m)= -(2*m)*t by ring]),
    fun t => mul_pos H.1 (exp_pos _),by positivity⟩

end UV.OpticalCurrentCone
