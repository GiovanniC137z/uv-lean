import UV.HeatLinkDisplacement

/-! The spin-weighted heat endpoint K and all of its polarized Fourier
moments coincide with the marked massive kinetic symbol used in the
lattice graph proof. -/

noncomputable section
open Real MeasureTheory UV.SectorPlane
open scoped ContDiff RealInnerProductSpace Matrix.Norms.L2Operator
namespace UV.HeatLinkMarks
local instance spinTransformMeasurable : MeasurableSpace DiracMatrix := borel _
local instance spinTransformBorel : BorelSpace DiracMatrix := ⟨rfl⟩

def spinKernel (σ : ℝ) (z : OSFourSpace) : DiracMatrix :=
  (density σ z/(2*σ^2):ℝ) • diracSlash z

theorem density_gradient {σ : ℝ} (hσ : 0<σ) (z v : OSFourSpace) :
    fderiv ℝ (density σ) z v = -(⟪z,v⟫/(2*σ^2))*density σ z := by
  let a := (4*σ^2)⁻¹
  let c := ((4*π*σ^2)^2)⁻¹
  have hd := (((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (-a)).exp).const_mul c
  change fderiv ℝ (fun x : OSFourSpace => c*exp (-a*‖x‖^2)) z v = _
  rw [hd.fderiv]
  change c * (exp (-a*‖z‖^2) * (-a * ((2 • innerSL ℝ z) v))) = -(⟪z,v⟫/(2*σ^2))*(c*exp (-a*‖z‖^2))
  rw [two_nsmul,ContinuousLinearMap.add_apply,innerSL_apply]
  dsimp only [a]; field_simp; ring

theorem spinKernel_gradient {σ : ℝ} (hσ : 0<σ) (z : OSFourSpace) :
    spinKernel σ z = ∑ j : Fin 4, ((-fderiv ℝ (density σ) z (osAxis j).val:ℝ):ℂ) • euclideanGamma j := by
  simp_rw [density_gradient hσ]
  unfold spinKernel diracSlash
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Complex.coe_smul,smul_smul]
  have hz : ⟪z,(osAxis j).val⟫ = z j := by simp [osAxis,EuclideanSpace.inner_single_right]
  rw [hz]
  congr 1
  push_cast
  ring

private theorem phase_coordinate_integrable {σ : ℝ} (hσ : 0<σ) (k : OSFourSpace) (j : Fin 4) :
    Integrable (fun z : OSFourSpace => phase k z * ((z j:ℂ) * (density σ z:ℂ))) := by
  apply (density_moment hσ 1).mono' (by unfold phase density wilsonHeatWindow; fun_prop)
  refine ae_of_all _ fun z => ?_
  simp only [norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_of_nonneg (density_pos hσ z).le,pow_one]
  exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le z j) (density_pos hσ _).le

private theorem scalar_coordinate {σ : ℝ} (hσ : 0<σ) (k : OSFourSpace) (j : Fin 4) :
    (∫ z : OSFourSpace, phase k z * ((z j:ℂ)*(density σ z:ℂ))) =
    Complex.I * (2*σ^2*k j*exp (-(σ^2*‖k‖^2)):ℝ) := by
  let f := fun z => (density σ z:ℂ)
  let g := fun k : OSFourSpace => exp (-(σ^2*‖k‖^2))
  have hchar : plusTransform f = Complex.ofRealCLM ∘ g := funext (density_transform hσ)
  have hf : AEStronglyMeasurable f := by dsimp [f,density,wilsonHeatWindow]; fun_prop
  have hm (n : ℕ) : Integrable (fun z : OSFourSpace => ‖z‖^n*‖f z‖) := by
    simpa only [f,Complex.norm_real,Real.norm_of_nonneg (density_pos hσ _).le] using density_moment hσ n
  have he := plus_marked_transform f hf hm (fun _ : Fin 1 => osAxis j) k
  rw [hchar,iteratedFDeriv_one_apply] at he
  have hd := ((hasStrictFDerivAt_norm_sq k).hasFDerivAt.const_mul (-(σ^2))).exp
  have hj : ⟪k,(osAxis j).val⟫ = k j := by simp [osAxis,EuclideanSpace.inner_single_right]
  have hgc : g = fun k : OSFourSpace => exp (-(σ^2)*‖k‖^2) := by funext; simp only [g,neg_mul]
  have hJac := Complex.ofRealCLM.hasFDerivAt.comp k hd
  rw [hgc,hJac.fderiv] at he
  have heq : ((exp (-(σ^2)*‖k‖^2)*(-(σ^2)*(2*k j)):ℝ):ℂ) =
      Complex.I * ∫ z : OSFourSpace, phase k z * ((z j:ℂ)*(density σ z:ℂ)) := by
    convert he using 1
    · simp [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,innerSL_apply,hj,two_mul]
      ring
    · rw [←integral_const_mul]
      congr 1
      funext z
      simp [f,osAxis,EuclideanSpace.inner_single_right,smul_eq_mul]
      ring
  calc
    _ = -Complex.I*(Complex.I*(∫ z : OSFourSpace, phase k z * ((z j:ℂ)*(density σ z:ℂ)))) := by rw [←mul_assoc]; simp
    _ = _ := by rw [←heq,neg_mul]; push_cast; ring

theorem spin_transform {σ : ℝ} (hσ : 0<σ) (k : OSFourSpace) :
    plusTransform (spinKernel σ) k = kinetic σ k := by
  let A := fun j (z : OSFourSpace) => phase k z * ((z j:ℂ)*(density σ z:ℂ))
  let c := ((2*σ^2:ℝ):ℂ)⁻¹
  have hJ (j : Fin 4) : Integrable (fun z => (c*A j z) • euclideanGamma j) :=
    ((phase_coordinate_integrable hσ k j).const_mul c).smul_const _
  have hp (z : OSFourSpace) : phase k z • spinKernel σ z =
      ∑ j, (c*A j z) • euclideanGamma j := by
    unfold spinKernel diracSlash
    rw [←Complex.coe_smul,smul_smul,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul]; congr 1; dsimp [c,A]; push_cast; ring
  unfold plusTransform
  simp_rw [hp]
  rw [integral_finset_sum _ (fun j _ => hJ j)]
  change _ = exp (-(σ^2*‖k‖^2)) • (Complex.I • (∑ j,(k j:ℂ) • euclideanGamma j))
  rw [←Complex.coe_smul,smul_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_smul_const,integral_const_mul,smul_smul]
  dsimp only [A]
  rw [scalar_coordinate hσ]
  congr 1
  dsimp [c]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hσ.ne']

theorem spin_moment {σ : ℝ} (hσ : 0<σ) (n : ℕ) :
    Integrable (fun z : OSFourSpace => ‖z‖^n*‖spinKernel σ z‖) := by
  have he (z : OSFourSpace) : ‖z‖^n*‖spinKernel σ z‖ =
      (2*σ^2)⁻¹*(‖z‖^(n+1)*density σ z) := by
    rw [spinKernel,norm_smul,wilson_slash_opnorm,Real.norm_of_nonneg (div_nonneg (density_pos hσ _).le (by positivity)),pow_succ]
    ring
  simp_rw [he]
  exact (density_moment hσ (n+1)).const_mul _

/-- The matrix vertex of every finite valence is the Fourier transform
of the actual spin-displacement kernel and each of its marked coordinates. -/
theorem spin_mark_transform {σ : ℝ} (hσ : 0<σ) {n : ℕ} (u : Fin n → UnitVector OSFourSpace) (k : OSFourSpace) :
    mark σ u k = ∫ z, phase k z • ((∏ j, Complex.I*(⟪z,(u j).val⟫:ℝ)) • spinKernel σ z) := by
  have hf : AEStronglyMeasurable (spinKernel σ) := by
    unfold spinKernel density wilsonHeatWindow diracSlash
    apply Measurable.aestronglyMeasurable
    apply Measurable.smul (by fun_prop)
    exact Finset.measurable_sum _ fun j _ => (Complex.continuous_ofReal.measurable.comp
      (EuclideanSpace.proj j).continuous.measurable).smul measurable_const
  rw [mark,←funext (spin_transform hσ)]
  exact plus_marked_transform _ hf (spin_moment hσ) u k

end UV.HeatLinkMarks
