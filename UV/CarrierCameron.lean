import UV.ContinueOSMassiveWick
import Mathlib.Probability.Moments.ComplexMGF

/-! Cameron translation on the full massive isonormal cylinder measure.
The density is derived from the real scalar MGF on every finite
direction. Applying complex MGF uniqueness to these real directions
identifies the complete shifted cylinder law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real Matrix
open scoped Topology ENNReal NNReal InnerProductSpace
namespace UV.CarrierTilt

abbrev V := OSMassiveFormSpace
abbrev Ω := OSMassiveSamples
abbrev Free (μ : Measure Ω) := IsProjectiveLimit (α := fun _ => ℝ)
  μ osMassiveHilbertCovariance.family

variable {μ : Measure Ω} (hμ : Free μ)
include hμ

theorem free_probability : IsProbabilityMeasure μ := by
  haveI (I : Finset V) : IsProbabilityMeasure (osMassiveHilbertCovariance.family I) :=
    @OSPositiveCovariance.law_probability _ _ I _ (Classical.decEq _) Subtype.val
  exact hμ.isProbabilityMeasure

theorem scalar_law (h : V) :
    μ.map (fun z => z h) = gaussianReal 0 ⟨‖h‖^2,sq_nonneg _⟩ := by
  classical
  haveI : IsProbabilityMeasure μ := free_probability hμ
  apply Measure.ext_of_charFun
  funext t
  let s : Unit → V := fun _ => h
  let a : Unit → ℝ := fun _ => t
  have hp := osPositiveGaussian_projection osMassiveHilbertCovariance μ hμ s
  have hL := MarkedPhoton.projectionLaw_characteristic _
    (osMassiveHilbertCovariance.pos s) a
  change MarkedPhoton.photonCharacteristic (osMassiveHilbertCovariance.law s) a = _ at hL
  erw [←hp,MarkedPhoton.photonCharacteristic,integral_map
    ((measurable_pi_lambda _ fun i => measurable_pi_apply (s i)).aemeasurable : AEMeasurable (fun x : Ω => x ∘ s) μ) (by fun_prop)] at hL
  rw [charFun_gaussianReal,charFun_apply_real,integral_map
    ((measurable_pi_apply h).aemeasurable : AEMeasurable (fun x : Ω => x h) μ) (by fun_prop)]
  simp [dotProduct,mulVec,s,a,osMassiveHilbertCovariance,real_inner_self_eq_norm_sq] at hL
  rw [hL]
  simp
  congr 1
  ring

theorem scalar_mgf (h : V) (a : ℝ) :
    mgf (fun z : Ω => z h) μ a = exp (‖h‖^2*a^2/2) := by
  rw [mgf_gaussianReal (scalar_law hμ h)]
  simp

theorem exp_integrable (h : V) : Integrable (fun z => exp (z h)) μ := by
  by_contra h'
  have e := scalar_mgf hμ h 1
  rw [mgf_undef (by simpa using h')] at e
  exact (exp_pos _).ne e

theorem linear_eval {ι : Type} [Fintype ι] (s : ι → V) (t : ι → ℝ) :
    ∀ᵐ z ∂μ, z (∑ i, t i • s i) = ∑ i, t i * z (s i) := by
  let f : Option ι → V := fun q => Option.elim q (∑ i, t i • s i) s
  let g : Option ι → ℝ := fun q => Option.elim q (-1) t
  have hz : ∑ i, g i • f i = 0 := by rw [Fintype.sum_option]; simp [g,f]
  filter_upwards [osMassiveField_linear_relation
    (osPositiveProcess_wick _ _ hμ) f g hz] with z h
  rw [Fintype.sum_option] at h
  simp [g,f] at h
  linarith

theorem linear_two (a b : ℝ) (x y : V) :
    ∀ᵐ z ∂μ, z (a • x+b • y) = a*z x+b*z y := by
  simpa [Fin.sum_univ_two] using linear_eval hμ ![x,y] ![a,b]

omit hμ in
def translate (h : V) (z : Ω) : Ω := fun q => z q + ⟪h,q⟫_ℝ

omit hμ in
theorem translate_measurable (h : V) : Measurable (translate h) :=
  measurable_pi_lambda _ fun q => (measurable_pi_apply q).add_const _

omit hμ in
def wx (h : V) (z : Ω) := exp (z h-‖h‖^2/2)

omit hμ in
def tilted (μ : Measure Ω) (h : V) :=
  μ.withDensity (fun z => ENNReal.ofReal (wx h z))

omit hμ in
theorem wx_measurable (h : V) : Measurable (wx h) := by unfold wx; fun_prop

omit hμ in
theorem tilted_integral (h : V) (f : Ω → ℝ) :
    (∫ z, f z ∂tilted μ h) = ∫ z, wx h z * f z ∂μ := by
  rw [tilted,integral_withDensity_eq_integral_toReal_smul
    (wx_measurable h).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp [wx,ENNReal.toReal_ofReal (exp_pos _).le]

theorem tilted_probability (h : V) : IsProbabilityMeasure (tilted μ h) := by
  have hi : Integrable (wx h) μ := by
    unfold wx
    simp_rw [exp_sub]
    exact (exp_integrable hμ h).div_const (exp (‖h‖^2/2))
  constructor
  rw [tilted,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (exp_pos _).le)]
  simp only [wx,exp_sub,integral_div]
  have hs := scalar_mgf hμ h 1
  simp [mgf] at hs
  rw [hs,div_self (exp_pos _).ne',ENNReal.ofReal_one]


theorem tilted_law (h q : V) :
    (tilted μ h).map (fun z => translate (-h) z q) = μ.map (fun z => z q) := by
  haveI := tilted_probability hμ h
  haveI := free_probability hμ
  let X := fun z => translate (-h) z q
  let Y := fun z : Ω => z q
  have me : Measurable X := (measurable_pi_apply q).comp (translate_measurable _)
  have e : mgf Y μ = mgf X (tilted μ h) := by
    funext a
    rw [show mgf Y μ a = _ from scalar_mgf hμ q a,mgf,tilted_integral]
    let c := -(‖h‖^2/2)-a*⟪h,q⟫_ℝ
    have hi : (∫ z, wx h z * exp (a * X z) ∂μ) =
        ∫ z, exp c * exp (z (h+a • q)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [linear_two hμ 1 a h q] with z hz
      simp only [one_smul,one_mul] at hz
      simp only [wx,X,translate,inner_neg_left,c,hz,←exp_add]
      congr 1
      ring
    have hL := scalar_mgf hμ (h+a • q) 1
    simp [mgf] at hL
    rw [hi,integral_const_mul,hL,←exp_add,norm_add_sq_real,real_inner_smul_right,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    unfold c;congr 1;ring
  have hI : integrableExpSet Y μ = univ := by
    apply eq_univ_of_forall
    intro a
    by_contra ha
    have hh := scalar_mgf hμ q a
    rw [mgf_undef ha] at hh
    exact (exp_pos _).ne hh
  apply Measure.ext_of_complexMGF_eq me.aemeasurable (measurable_pi_apply q).aemeasurable
  symm
  funext a
  exact eqOn_complexMGF_of_mgf e (show a.re ∈ interior (integrableExpSet Y μ) by simp [hI])

theorem translate_law (h : V) : (tilted μ h).map (translate (-h)) = μ := by
  classical
  haveI := tilted_probability hμ h
  haveI := free_probability hμ
  haveI (I : Finset V) : IsProbabilityMeasure (osMassiveHilbertCovariance.family I) :=
    @OSPositiveCovariance.law_probability _ _ I _ (Classical.decEq _) Subtype.val
  suffices hh : Free ((tilted μ h).map (translate (-h))) from hh.unique hμ
  intro I
  letI : DecidableEq I := Classical.decEq _
  unfold OSPositiveCovariance.family OSPositiveCovariance.law
  refine MarkedPhoton.gaussian_projection_law_eq _ _ _ ?_
  intro t
  let q := ∑ i : I, t i • i.val
  let X := fun z => translate (-h) z q
  have hx : Measurable X := (measurable_pi_apply q).comp (translate_measurable _)
  have ac : tilted μ h ≪ μ := withDensity_absolutelyContinuous _ _
  have eq : ∀ᵐ z ∂tilted μ h, t ⬝ᵥ I.restrict (translate (-h) z) = X z := by
    filter_upwards [ac.ae_le (linear_eval hμ (fun i : I => i.val) t)] with z hz
    simp only [dotProduct,Finset.restrict,translate,X,q,hz,inner_sum,real_inner_smul_right,
      mul_add,Finset.sum_add_distrib]
  have eq' : ∀ᵐ z ∂μ, t ⬝ᵥ I.restrict z = z q := by
    exact (linear_eval hμ (fun i : I => i.val) t).mono fun _ hz => hz.symm
  let f := fun x : ℝ => Complex.exp ((x : ℂ)*Complex.I)
  have mf : Measurable f := by unfold f;fun_prop
  have hv := MarkedPhoton.projectionLaw_characteristic _
    (osMassiveHilbertCovariance.pos (fun i : I => i.val)) t
  change MarkedPhoton.photonCharacteristic (osMassiveHilbertCovariance.family I) t = _ at hv
  rw [← hμ I] at hv
  refine Eq.trans ?_ hv
  erw [MarkedPhoton.photonCharacteristic,MarkedPhoton.photonCharacteristic,
    integral_map (Finset.measurable_restrict I).aemeasurable (by fun_prop),
    integral_map (translate_measurable (-h)).aemeasurable
      ((mf.comp ((by fun_prop : Measurable (fun x : I → ℝ => t ⬝ᵥ x)).comp
        (Finset.measurable_restrict I))).aestronglyMeasurable),
    integral_map (Finset.measurable_restrict I).aemeasurable (by fun_prop)]
  calc
    _ = ∫ z, f (X z) ∂tilted μ h :=
      integral_congr_ae (eq.mono fun _ hx' => congrArg f hx')
    _ = ∫ z, f (z q) ∂μ := by
      rw [←integral_map hx.aemeasurable mf.aestronglyMeasurable,
        show (tilted μ h).map X = _ from tilted_law hμ h q,
        integral_map (measurable_pi_apply q).aemeasurable mf.aestronglyMeasurable]
    _ = _ := integral_congr_ae (eq'.mono fun _ hx' => congrArg f hx'.symm)

theorem cameron (h : V) (f : Ω → ℝ) (hf : Measurable f) :
    (∫ z, wx h z * f z ∂μ) = ∫ z, f (translate h z) ∂μ := by
  rw [← tilted_integral]
  symm
  calc
    _ = ∫ z, f (translate h z) ∂(tilted μ h).map (translate (-h)) := by rw [translate_law hμ]
    _ = _ := by
      erw [integral_map (translate_measurable (-h)).aemeasurable
        (hf.comp (translate_measurable h)).aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards with z
      change f (translate h (translate (-h) z)) = f z
      congr 1
      ext q
      simp [translate]

end UV.CarrierTilt
