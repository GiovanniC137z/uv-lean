import UV.RelativeChordEndpoint
import UV.RelativeChordImages

/-! The heat lift of the massive free Dirac inverse on the locked
Euclidean plane, in the plus-sign Fourier convention of the chord. -/
noncomputable section
namespace UV.RelativeSoft
open MeasureTheory Set Real UV.HeatLinkMarks
open scoped Matrix.Norms.L2Operator
local instance : MeasurableSpace DiracMatrix := borel _
local instance : BorelSpace DiracMatrix := ⟨rfl⟩

def diracHeatSlice (m t : ℝ) (z : OSFourSpace) : DiracMatrix :=
  exp (-(m^2)*t) • ((density (sqrt t) z) • (m • (1:DiracMatrix))-spinKernel (sqrt t) z)

def diracGreenLift (m : ℝ) (z : OSFourSpace) := ∫ t in Ioi 0, diracHeatSlice m t z

private theorem phase_slice_major {m t : ℝ} (hm : 0<m) (ht : 0<t) (k z : OSFourSpace) :
    ‖phase k z • diracHeatSlice m t z‖ ≤ exp (-(m^2)*t)*
      (m*density (sqrt t) z+liftSize (sqrt t) z) := by
  have hd := (density_pos (sqrt_pos.mpr ht) z).le
  rw [norm_smul,phase_norm,one_mul,diracHeatSlice,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply (norm_sub_le ..).trans
  simp only [norm_smul,Real.norm_of_nonneg hd,Real.norm_of_nonneg hm.le,norm_one,mul_one]
  rw [mul_comm m]; apply add_le_add_left
  rw [spinKernel,norm_smul,wilson_slash_opnorm,Real.norm_of_nonneg (div_nonneg hd (by positivity))]
  unfold liftSize
  rw [sq_sqrt ht.le]
  have h := mul_nonneg hd (norm_nonneg z)
  field_simp
  nlinarith

private theorem phase_slice_meas (m : ℝ) (k : OSFourSpace) : Measurable
    (fun q : ℝ × OSFourSpace => phase k q.2 • diracHeatSlice m q.1 q.2) := by
  unfold diracHeatSlice spinKernel diracSlash density wilsonHeatWindow phase
  fun_prop

private theorem heat_mass {t : ℝ} (ht : 0<t) : (∫ z,density (sqrt t) z)=1 := by
  have h := density_transform (sqrt_pos.mpr ht) 0
  simpa [phase,integral_complex_ofReal] using h

private theorem green_joint {m : ℝ} (hm : 0<m) (k : OSFourSpace) :
    Integrable (fun q : ℝ × OSFourSpace => phase k q.2 • diracHeatSlice m q.1 q.2)
      ((volume.restrict (Ioi 0)).prod volume) := by
  let H := fun t : ℝ => fun z : OSFourSpace => exp (-(m^2)*t)*(m*density (sqrt t) z+liftSize (sqrt t) z)
  have h (t : ℝ) (ht : 0<t) : Integrable (H t) ∧
      (∫ z,H t z)=exp (-(m^2)*t)*(m+2*Gamma (5/2)/sqrt t) := by
    have hd : Integrable (density (sqrt t)) := by simpa using density_moment (sqrt_pos.mpr ht) 0
    obtain ⟨hl,val⟩ := relative_chord_lift_mass (sqrt_pos.mpr ht)
    exact ⟨((hd.const_mul m).add hl).const_mul _,by
      dsimp only [H]; rw [integral_const_mul,integral_add (hd.const_mul m) hl,integral_const_mul,heat_mass ht, mul_one,val]⟩
  have hi : IntegrableOn (fun t : ℝ => exp (-(m^2)*t)*(m+2*Gamma (5/2)/sqrt t)) (Ioi 0) := by
    have hx := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sq_pos_of_pos hm)) 0
    have hy := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=-(1/2:ℝ)) (b:=m^2)
      (by norm_num) le_rfl (sq_pos_of_pos hm)
    refine ((hx.const_mul m).add (hy.const_mul (2*Gamma (5/2)))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [rpow_one, rpow_neg (le_of_lt ht),←sqrt_eq_rpow,Pi.add_apply]
    ring
  have mj := phase_slice_meas m k
  apply (integrable_prod_iff mj.aestronglyMeasurable).mpr
  have hsec (t : ℝ) (ht : 0<t) : Integrable (fun z => phase k z • diracHeatSlice m t z) :=
    (h t ht).1.mono' ((mj.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) (ae_of_all _ (phase_slice_major hm ht k))
  refine ⟨(ae_restrict_mem measurableSet_Ioi).mono (fun t ht => hsec t ht),
    hi.mono' mj.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),←(h t ht).2]
  exact integral_mono (hsec t ht).norm (h t ht).1 (phase_slice_major hm ht k)

private theorem heat_slice_transform (m : ℝ) {t : ℝ} (ht : 0<t) (k : OSFourSpace) :
    plusTransform (diracHeatSlice m t) k =
      exp (-(‖k‖^2+m^2)*t) • freeDiracNumerator m k := by
  let σ := sqrt t
  have hs : 0<σ := sqrt_pos.mpr ht
  let A := fun z => phase k z*(density σ z:ℂ)
  let D := fun z => phase k z • spinKernel σ z
  have hA : Integrable A := by
    apply (density_moment hs 0).mono' (by dsimp [A,phase,density,wilsonHeatWindow]; fun_prop)
    exact ae_of_all _ fun z => by simp [A,phase_norm,abs_of_pos (density_pos hs z)]
  have hD : Integrable D := by
    apply (spin_moment hs 0).mono' (by dsimp [D,phase,spinKernel,density,wilsonHeatWindow,diracSlash]; fun_prop)
    exact ae_of_all _ fun z => by simp [D,norm_smul,phase_norm]
  have eqn z : phase k z • diracHeatSlice m t z = exp (-(m^2)*t) •
      (A z • (m • (1:DiracMatrix))-D z) := by
    rw [diracHeatSlice,smul_comm (phase k z),smul_sub]
    congr 2
    exact (mul_smul (phase k z) (density σ z:ℂ) _).symm
  unfold plusTransform
  simp_rw [eqn]
  rw [integral_smul,integral_sub (hA.smul_const _) hD,integral_smul_const]
  change _ • ((∫ z,A z) • _ - plusTransform (spinKernel σ) k) = _
  rw [spin_transform hs,density_transform hs,kinetic]
  change _ • (exp (-(σ^2*‖k‖^2)) • (m • (1:DiracMatrix)) -
    exp (-(σ^2*‖k‖^2)) • (Complex.I • diracSlash k)) = _
  rw [←smul_sub,smul_smul,←exp_add]
  have he : -(m^2)*t + -(σ^2*‖k‖^2) = -(‖k‖^2+m^2)*t := by dsimp only [σ]; rw [sq_sqrt ht.le]; ring
  rw [he]; congr 1
  simp [freeDiracNumerator,sub_eq_add_neg,add_comm]

/-- The actual spatial kernel obtained by integrating the massive
spin heat slices has the free Dirac propagator as its Fourier transform,
including at the zero momentum. -/
theorem relative_chord_green_transform {m : ℝ} (hm : 0<m) (k : OSFourSpace) :
    plusTransform (diracGreenLift m) k = freeDiracPropagator m k := by
  unfold plusTransform diracGreenLift
  simp_rw [←integral_smul]
  rw [←integral_integral_swap (f := fun t z => phase k z • diracHeatSlice m t z) (green_joint hm k)]
  have he := setIntegral_congr_fun (μ := (volume : Measure ℝ)) (s := Ioi (0:ℝ)) measurableSet_Ioi
    (fun t (ht : 0<t) => heat_slice_transform m ht k)
  change (∫ t in Ioi 0, plusTransform (diracHeatSlice m t) k) = _
  rw [he,integral_smul_const,integral_exp_mul_Ioi (neg_lt_zero.mpr (by positivity : 0<‖k‖^2+m^2)) 0]
  simp only [mul_zero,exp_zero,neg_div_neg_eq,one_div,freeDiracPropagator,←Complex.coe_smul,Complex.ofReal_inv]

theorem relative_chord_green_integrable {m : ℝ} (hm : 0<m) : Integrable (diracGreenLift m) := by
  simpa [phase,diracGreenLift] using (green_joint hm 0).integral_prod_right

/-- Off the diagonal the proper-time majorant controls the operator norm
of the actual matrix kernel with the four-dimensional heat normalization. -/
theorem relative_chord_green_major {m : ℝ} (hm : 0<m) (z : OSFourSpace) (hz : z≠0) :
    ‖diracGreenLift m z‖ ≤ ((4*π)^2)⁻¹ * massiveLiftCost m ‖z‖ := by
  let C := ((4*π)^2)⁻¹
  have hC : 0<C := by dsimp [C]; positivity
  have hr := norm_pos_iff.mpr hz
  have pt (t : ℝ) (ht : 0<t) : ‖diracHeatSlice m t z‖ ≤ C*massiveLiftDensity m ‖z‖ t := by
    have hh := phase_slice_major hm ht 0 z
    simp only [phase,inner_zero_right,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul] at hh
    apply hh.trans_eq
    simp only [liftSize,density_eq,sq_sqrt ht.le,massiveLiftDensity,C]
    rw [show -(‖z‖^2/4)*t⁻¹-m^2*t = -(m^2)*t + (-‖z‖^2/(4*t)) by ring,exp_add]
    field_simp
  have iM := (relative_chord_free_lift hm hr).1.const_mul C
  have hmeas := (phase_slice_meas m 0).comp (measurable_id.prodMk (measurable_const (a := z)))
  simp [phase] at hmeas
  have hi : IntegrableOn (fun t => diracHeatSlice m t z) (Ioi 0) :=
    iM.mono' hmeas.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => pt t ht)
  refine (norm_integral_le_integral_norm _).trans ?_
  exact (setIntegral_mono_on hi.norm iM measurableSet_Ioi pt).trans_eq (integral_const_mul ..)

/-- At a dual torus character, integrating the periodized massive
Dirac heat lift over one cell recovers exactly the free spin matrix.
The character uses the plus-sign convention of the locked plane. -/
theorem relative_chord_periodic_green (b : NormalReciprocalBasis) {m : ℝ} (hm : 0<m)
    (k : OSFourSpace) (dual : ∀ w : NormalReciprocalLattice b, phase k w = 1) :
    (∫ z in ZSpan.fundamentalDomain b, phase k z •
      (∑' w : NormalReciprocalLattice b, diracGreenLift m ((w:OSFourSpace)+z))) =
      freeDiracPropagator m k := by
  let L := NormalReciprocalLattice b
  letI : MeasurableVAdd L OSFourSpace := inferInstanceAs (MeasurableVAdd (NormalReciprocalLattice b).toAddSubgroup OSFourSpace)
  letI : VAddInvariantMeasure L OSFourSpace volume := inferInstanceAs (VAddInvariantMeasure (NormalReciprocalLattice b).toAddSubgroup OSFourSpace volume)
  let f := fun z : OSFourSpace => phase k z • diracGreenLift m z
  have mf : Measurable f := by
    have hh := ((phase_slice_meas m k).stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioi 0))).measurable
    simpa only [f,diracGreenLift,integral_smul] using hh
  have hi : Integrable f := by
    simpa only [f,diracGreenLift,integral_smul] using (green_joint hm k).integral_prod_right
  have hf (w : L) (z : OSFourSpace) : f ((w:OSFourSpace)+z) = phase k z • diracGreenLift m ((w:OSFourSpace)+z) := by
    have he : phase k ((w:OSFourSpace)+z) = phase k w * phase k z := by
      simp [phase,inner_add_left,add_mul,Complex.exp_add]
    dsimp only [f]; rw [he,dual w,one_mul]
  let cell := ZSpan.isAddFundamentalDomain b volume
  have total := cell.lintegral_eq_tsum'' (fun z => ‖f z‖ₑ)
  have fin : (∑' w : L, ∫⁻ z in ZSpan.fundamentalDomain b, ‖f ((w:OSFourSpace)+z)‖ₑ) ≠ ⊤ :=
    (show _ = ∫⁻ z, ‖f z‖ₑ from total.symm) ▸ hi.2.ne
  calc
    _ = ∫ z in ZSpan.fundamentalDomain b, ∑' w : L, f ((w:OSFourSpace)+z) := by
      apply setIntegral_congr_fun (ZSpan.fundamentalDomain_measurableSet b)
      intro z _
      simp_rw [hf,tsum_const_smul'']
      rfl
    _ = ∑' w : L, ∫ z in ZSpan.fundamentalDomain b, f ((w:OSFourSpace)+z) :=
      integral_tsum (fun w => (mf.comp (measurable_const.add measurable_id)).aestronglyMeasurable) fin
    _ = ∫ z, f z := (cell.integral_eq_tsum'' f hi).symm
    _ = _ := relative_chord_green_transform hm k

end UV.RelativeSoft
