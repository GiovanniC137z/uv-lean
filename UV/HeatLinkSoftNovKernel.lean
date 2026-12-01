import UV.HeatLinkSoftNovSchwartz
import UV.ContinueThinCurrent
import Mathlib.Analysis.Distribution.FourierSchwartz

/-! Fourier inversion on the four axes of the locked Euclidean plane,
using the positive angular phase of the manuscript. -/
noncomputable section
namespace UV.HeatLinkMarks
open Real MeasureTheory Set UV.SectorPlane
open scoped RealInnerProductSpace FourierTransform SchwartzMap Matrix.Norms.L2Operator

local instance softKernelMatrixMeasurable : MeasurableSpace DiracMatrix := borel _
local instance softKernelMatrixBorel : BorelSpace DiracMatrix := ⟨rfl⟩

private def angularScale : OSFourSpace ≃L[ℝ] OSFourSpace :=
  (LinearEquiv.smulOfUnit (M:=OSFourSpace) (Units.mk0 (-2*π) (by positivity))).toContinuousLinearEquiv

/-- Angular-frequency inverse transform determined by the positive plane
wave: its ordinary displacement integral has symbol f(k). -/
def displacementTransform : 𝓢(OSFourSpace,DiracMatrix) →L[ℂ] 𝓢(OSFourSpace,DiracMatrix) :=
  (SchwartzMap.fourierTransformCLE ℂ).symm.toContinuousLinearMap.comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ angularScale)

theorem displacement_transform_inverts (f : 𝓢(OSFourSpace,DiracMatrix)) (k : OSFourSpace) :
    (∫ z, thinPlaneWave k z • displacementTransform f z) = f k := by
  let y := angularScale.symm k
  have hy : (-2*π) • y = k := angularScale.apply_symm_apply k
  have h := congrArg (fun F : 𝓢(OSFourSpace,DiracMatrix) => F y)
    ((SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ angularScale f))
  change 𝓕 (displacementTransform f) y = f (angularScale y) at h
  rw [Real.fourierIntegral_eq',angularScale.apply_symm_apply] at h
  convert h using 1
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change _ = Complex.exp (↑(-2*π*⟪z,y⟫) * Complex.I) • _
  rw [←real_inner_smul_right,hy]
  change Complex.exp (Complex.I*(⟪k,z⟫:ℝ)) • _ = _
  rw [real_inner_comm z k,mul_comm Complex.I]

/-- All weighted L¹ moments of the normalized regular displacement
kernel are bounded uniformly for v≥m>0. Together with the identity delta
this controls the full free resolvent as a weighted kernel measure. -/
theorem regular_kernel_moment_uniform {σ m : ℝ} (hσ : 0<σ) (hm : 0<m) (d : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (v : ℝ) (hv : m≤v),
      let K := displacementTransform (normalizedHeatMultiplier hσ (hm.trans_le hv))
      Integrable (fun z => (1+‖z‖)^d*‖K z‖) ∧ (∫ z,(1+‖z‖)^d*‖K z‖) ≤ C := by
  let f := fun v : Ici m => normalizedHeatMultiplier hσ (hm.trans_le v.property)
  have hs := schwartz_withSeminorms ℂ OSFourSpace DiracMatrix
  have hb : Bornology.IsVonNBounded ℂ (range f) := by
    apply hs.isVonNBounded_iff_seminorm_bounded.mpr
    rintro ⟨i,j⟩
    obtain ⟨C,hC,h⟩ := free_heat_resolvent_all_seminorms hσ hm i j
    refine ⟨C+1,by linarith,?_⟩
    rintro _ ⟨v,rfl⟩
    apply lt_of_le_of_lt _ (lt_add_one C)
    apply SchwartzMap.seminorm_le_bound ℂ i j _ hC
    intro z
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z)
      (by linarith : ‖z‖≤1+‖z‖) i) (norm_nonneg _)).trans (h v v.property z)
  have hout := hb.image displacementTransform
  obtain ⟨B,hB,HB⟩ := hs.isVonNBounded_iff_finset_seminorm_bounded.mp hout (Finset.Iic (d+6,0))
  let A := 2^(d+6)*B
  let g := fun z : OSFourSpace => (1+‖z‖)^(-(6:ℝ))
  have hg : Integrable g := integrable_one_add_norm (by norm_num [finrank_euclideanSpace])
  have hg0 (z) : 0≤g z := by dsimp [g]; positivity
  refine ⟨A * ∫ z,g z,mul_nonneg (by dsimp [A]; positivity) (integral_nonneg hg0),?_⟩
  intro v hv K
  have hK : K ∈ displacementTransform '' (range f) :=
    ⟨f ⟨v,hv⟩,⟨⟨v,hv⟩,rfl⟩,rfl⟩
  have hpt (z : OSFourSpace) : (1+‖z‖)^d*‖K z‖ ≤ A*g z := by
    have H := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℂ) (m:=(d+6,0)) (le_refl _) (le_refl _) K z
    rw [norm_iteratedFDeriv_zero] at H
    have HH := H.trans (mul_le_mul_of_nonneg_left (HB K hK).le (by positivity))
    rw [show g z=((1+‖z‖)^6)⁻¹ by dsimp [g]; rw [rpow_neg (by positivity),rpow_ofNat],←div_eq_mul_inv,
      le_div_iff₀ (pow_pos (by positivity) 6)]
    exact (Eq.trans_le (by rw [pow_add]; ring) HH)
  have hF : Measurable (fun z => (1+‖z‖)^d*‖K z‖) :=
    ((measurable_const.add measurable_norm).pow_const _).mul K.continuous.norm.measurable
  have hi := (hg.const_mul A).mono' hF.aestronglyMeasurable (ae_of_all _ fun z =>
    (Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by positivity) d) (norm_nonneg (K z)))).le.trans (hpt z))
  exact ⟨hi,(integral_mono hi (hg.const_mul A) hpt).trans_eq (integral_const_mul ..)⟩

/-- Regular position-space part of the massive free inverse. The omitted
atomic part has matrix weight v⁻¹I at the origin. -/
def regularHeatKernel {σ v : ℝ} (hσ : 0<σ) (hv : 0<v) (z : OSFourSpace) : DiracMatrix :=
  ((v:ℂ)^2)⁻¹ • displacementTransform (normalizedHeatMultiplier hσ hv) z

theorem regular_heat_kernel_symbol {σ v : ℝ} (hσ : 0<σ) (hv : 0<v) (k : OSFourSpace) :
    (∫ z,thinPlaneWave k z • regularHeatKernel hσ hv z) = resolventRemainder v σ k := by
  simp_rw [regularHeatKernel,smul_comm (thinPlaneWave k _) (((v:ℂ)^2)⁻¹)]
  rw [integral_smul,displacement_transform_inverts]
  change ((v:ℂ)^2)⁻¹ • ((v:ℂ)^2 • resolventRemainder v σ k) = _
  apply inv_smul_smul₀
  exact pow_ne_zero _ (by exact_mod_cast hv.ne')

/-- Total weighted kernel cost of the free inverse, including the point
mass. A single inverse costs at most C/v in each polynomial weight. -/
theorem full_free_kernel_weighted {σ m : ℝ} (hσ : 0<σ) (hm : 0<m) (d : ℕ) :
    ∃ B : ℝ, 0≤B ∧ ∀ (v : ℝ) (hv : m≤v),
      let w := fun z : OSFourSpace => (1+‖z‖)^d*‖regularHeatKernel hσ (hm.trans_le hv) z‖
      Integrable w ∧ v⁻¹ + ∫ z,w z ≤ B/v := by
  obtain ⟨C,hC,H⟩ := regular_kernel_moment_uniform hσ hm d
  refine ⟨1+C/m,by positivity,?_⟩
  intro v hv w
  have hvp := hm.trans_le hv
  let K := displacementTransform (normalizedHeatMultiplier hσ hvp)
  have eq (z : OSFourSpace) : w z = (v^2)⁻¹*((1+‖z‖)^d*‖K z‖) := by
    dsimp only [w,regularHeatKernel]
    rw [norm_smul,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg hvp.le]
    ring
  rw [funext eq]
  obtain ⟨hi,h⟩ := H v hv
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul]
  apply (add_le_add_left (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (sq_nonneg v))) _).trans
  calc v⁻¹+(v^2)⁻¹*C = (1+C/v)/v := by field_simp
       _ ≤ _ := div_le_div_of_nonneg_right (add_le_add_left (div_le_div_of_nonneg_left hC hm hv) 1) hvp.le

/-- The actual position-space remainder is jointly measurable in a
positive mass and the displacement, including the Fourier integration. -/
theorem regular_heat_kernel_measurable {Z : Type*} [MeasurableSpace Z] {σ : ℝ} (hσ : 0<σ)
    {v : Z → ℝ} (hv : ∀x, 0<v x) (hvm : Measurable v) {z : Z → OSFourSpace} (hz : Measurable z) :
    Measurable (fun x => regularHeatKernel hσ (hv x) (z x)) := by
  let q := fun k : OSFourSpace => exp (-(σ^2*‖angularScale k‖^2)) • angularScale k
  have hq : Measurable q :=
    ((measurable_const.mul (angularScale.continuous.measurable.norm.pow_const (2:ℕ))).neg.exp).smul
      angularScale.continuous.measurable
  have hsl : Continuous diracSlash := by
    unfold diracSlash
    exact continuous_finset_sum _ (fun j _ =>
      (Complex.continuous_ofReal.comp (EuclideanSpace.proj j).continuous).smul continuous_const)
  have H (x : Z) (k : OSFourSpace) :
      propagator (v x) σ (angularScale k) = freeDiracPropagator (v x) (q k) := by
    simpa only [q,propagator,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.norm_map] using
      (locked_free_inverse (hv x) σ (UV.HeatMaxwell.heatSectorCoordinates.symm (angularScale k))).1
  let F := fun t : Z×OSFourSpace =>
    Complex.exp (↑(2*π*inner ℝ t.2 (z t.1))*Complex.I) •
      normalizedHeatMultiplier hσ (hv t.1) (angularScale t.2)
  have hc : Measurable (fun t : Z×OSFourSpace => (v t.1:ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (hvm.comp measurable_fst)
  have denom : Measurable (fun t : Z×OSFourSpace => ((‖q t.2‖^2+(v t.1)^2 : ℝ):ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (((hq.comp measurable_snd).norm.pow_const 2).add
      ((hvm.comp measurable_fst).pow_const 2))
  have hn : Measurable (fun t : Z×OSFourSpace => freeDiracNumerator (v t.1) (q t.2)) :=
    (measurable_const.smul (hsl.measurable.comp (hq.comp measurable_snd))).add (hc.smul measurable_const)
  have hd : Measurable (fun t : Z×OSFourSpace => (freeDiracPropagator (v t.1) (q t.2))) := denom.inv.smul hn
  have hM : Measurable (fun t : Z×OSFourSpace => normalizedHeatMultiplier hσ (hv t.1) (angularScale t.2)) := by
    change Measurable (fun t : Z×OSFourSpace => (v t.1:ℂ)^2 •
      (propagator (v t.1) σ (angularScale t.2)-(v t.1:ℂ)⁻¹ • (1:DiracMatrix)))
    simp_rw [H]
    exact (hc.pow_const 2).smul (hd.sub (hc.inv.smul measurable_const))
  have hF : Measurable F := by
    apply Measurable.smul _ hM
    have hi : Measurable (fun t : Z×OSFourSpace => inner ℝ t.2 (z t.1)) :=
      (continuous_fst.inner (𝕜:=ℝ) continuous_snd).measurable.comp
      (measurable_snd.prodMk (hz.comp measurable_fst))
    exact (Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul hi)).mul_const Complex.I))
  have he (x) : regularHeatKernel hσ (hv x) (z x) = ((v x:ℂ)^2)⁻¹ • ∫ k,F (x,k) := by
    unfold regularHeatKernel displacementTransform
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,SchwartzMap.fourierTransformCLE_symm_apply,
      Real.fourierIntegralInv_eq']
    rfl
  simp_rw [he]
  exact ((Complex.continuous_ofReal.measurable.comp hvm).pow_const 2).inv.smul
    hF.stronglyMeasurable.integral_prod_right'.measurable

end UV.HeatLinkMarks
