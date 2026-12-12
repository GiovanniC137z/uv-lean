import UV.SwitchedFinishDisplays

/-! Rooted soft subtraction at measured Wilson vertices and the
integrated one-frequency bound after the two soft gains. -/
noncomputable section
namespace UV.ClosedReturn
open UV.OpticalPairVolume UV.SeamResummed UV.RevisionSpectrum
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology ContDiff


def softRootPhase (ν t a:ℝ) (p x:Spatial) :=
  Complex.exp ((↑(ν*t+⟪p,x⟫):ℂ)*Complex.I-(a*‖p‖:ℝ))

theorem soft_root_difference {T t a:ℝ} (ht:t∈Icc 0 T) (ha:0≤a)
    (ν:ℝ) (p x X:Spatial) :
    ‖softRootPhase ν t a p x - Complex.exp (↑⟪p,X⟫*Complex.I)‖ ≤
      2*min 1 (T*|ν|+‖p‖*(a+‖x-X‖)) := by
  let z:ℂ := ↑(ν*t+⟪p,x-X⟫)*Complex.I-(a*‖p‖:ℝ)
  have eq : softRootPhase ν t a p x - Complex.exp (↑⟪p,X⟫*Complex.I) =
      (Complex.exp z-1)*Complex.exp (↑⟪p,X⟫*Complex.I) := by
    rw [sub_mul,one_mul,←Complex.exp_add]
    unfold softRootPhase z
    rw [inner_sub_right]
    push_cast;ring_nf
  rw [eq,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,mul_min_of_nonneg _ _ zero_le_two,mul_one]
  have h : ‖Complex.exp z - 1‖ ≤ 2 := by
    have cap : ‖Complex.exp z‖≤1 := by
      rw [Complex.norm_exp,exp_le_one_iff]
      simp only [z,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.I_re,Complex.I_im,
        Complex.ofReal_im,mul_zero,zero_mul,sub_zero]
      exact sub_nonpos.mpr (by positivity)
    exact (norm_sub_le _ _).trans (by rw [norm_one];linarith)
  refine le_min h ?_
  have bound : ‖z‖ ≤ T*|ν|+‖p‖*(a+‖x-X‖) := by
    unfold z
    apply (norm_sub_le _ _).trans
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (show 0≤a*‖p‖ by positivity),Real.norm_eq_abs]
    have u := abs_add_le (ν*t) ⟪p,x-X⟫
    rw [abs_mul,abs_of_nonneg ht.1] at u
    linarith only [u,mul_le_mul_of_nonneg_left ht.2 (abs_nonneg ν),abs_real_inner_le_norm p (x-X)]
  rcases le_or_gt ‖z‖ 1 with small|large
  · exact (Complex.norm_exp_sub_one_le small).trans (mul_le_mul_of_nonneg_left bound zero_le_two)
  · linarith only [bound,h,large]

theorem soft_jump_difference {T t a:ℝ} (ht:t∈Icc 0 T) (ha:a∈Icc (0:ℝ) 1)
    (ν:ℝ) (p x X z:Spatial) :
    ‖softRootPhase ν t (a+‖z‖) p x - Complex.exp (↑⟪p,X⟫*Complex.I)‖ ≤
      2*min 1 (T*|ν|+‖p‖*(1+‖z‖+‖x-X‖)) :=
  (soft_root_difference ht (add_nonneg ha.1 (norm_nonneg z)) ν p x X).trans (by gcongr;exact ha.2)

theorem soft_two_end_frequency {k:ℝ} (hk:0<k) :
    let F := fun ν:ℝ=>min 1 (|ν|+k)^2/(ν^2+k^2)
    Integrable F ∧ (∫ ν,F ν) ≤ 4*π := by
  intro F
  have cap (ν:ℝ) : F ν ≤ 4*(1+ν^2)⁻¹ := by
    unfold F
    rw [←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    have a := pow_le_pow_left₀ (le_min (by norm_num : (0:ℝ)≤1) (by positivity))
      (min_le_right 1 (|ν|+k)) 2
    have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (le_min (by norm_num : (0:ℝ)≤1) (by positivity)) (min_le_left (1:ℝ) (|ν|+k)) 2) (sq_nonneg ν)
    nlinarith only [a,b,sq_nonneg (|ν|-k),sq_abs ν,sq_nonneg k,sq_nonneg ν]
  have dom := integrable_inv_one_add_sq.const_mul 4
  have i : Integrable F := dom.mono' (Measurable.aestronglyMeasurable (by unfold F;fun_prop)) (.of_forall fun ν=>
    (Real.norm_of_nonneg (show 0≤F ν by unfold F;positivity)).le.trans (cap ν))
  exact ⟨i,(integral_mono i dom cap).trans_eq (by rw [integral_const_mul,integral_univ_inv_one_add_sq])⟩

/-- Interior divergence-form generator. The two derivatives shown here
are taken in their respective radial and angular coordinates. -/
theorem quartic_polar_generator (f g:ℝ→ℝ) {r:ℝ} (hr:0<r) (θ:ℝ)
    (hf:DifferentiableAt ℝ f r) (hg:DifferentiableAt ℝ g θ) :
    (deriv (fun x=>x^4*f x) r + deriv (fun y=>r⁻¹^4*g y) θ)/r^4 =
      deriv f r + 4/r*f r + r⁻¹^8*deriv g θ := by
  have hr' : deriv (fun x=>x^4*f x) r = (↑(4:ℕ)*r^(4-1)*1)*f r+r^4*deriv f r :=
    (((hasDerivAt_id' r).pow 4).mul hf.hasDerivAt).deriv
  rw [hr', (hg.hasDerivAt.const_mul _).deriv]
  norm_num
  field_simp
  ring

/-- Fourier mode of the longitudinal current transporting a measured
charge density when only the measurement depth changes. -/
theorem normal_charge_current {t:ℝ} (a:ℝ→ℝ) (ha:DifferentiableAt ℝ a t)
    {k:ℝ} (hk:0<k) (e ρ:ℂ) :
    let J := e*(Complex.I*k)/(k:ℂ)^2 *
      deriv (fun x=> (exp (-(a x*k)):ℂ)*ρ) t
    (-Complex.I*k)*J = e*(↑(-deriv a t*k*exp (-(a t*k)))*ρ) := by
  intro J
  unfold J
  have h := (((ha.hasDerivAt.mul_const k).neg.exp).ofReal_comp.mul_const ρ).deriv
  simp only [Pi.neg_apply] at h
  rw [h]
  have nz : (k:ℂ)≠0 := by exact_mod_cast hk.ne'
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq]

end UV.ClosedReturn
