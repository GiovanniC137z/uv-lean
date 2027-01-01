import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! The boost overlap is continued from the real line using its own
spectral moments. The transfer invariant, not the sector-plane pole unit,
is analytically continued. -/
noncomputable section
namespace UV.EditionMoment
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology
variable {μ : Measure ℝ}

def overlap (μ : Measure ℝ) (z : ℂ) :=
  ∫ x : ℝ, Complex.cos (z*x) ∂μ

private theorem interior_exp
    (mom : ∀ r : ℝ, |r| < π → Integrable (fun x : ℝ => exp (r*x)) μ)
    {z : ℂ} (hz : |z.re| < π) :
    z.re ∈ interior (integrableExpSet id μ) := by
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (Ioo_mem_nhds (abs_lt.mp hz).1 (abs_lt.mp hz).2)
      (fun r hr => mom r (abs_lt.mpr hr)))

private theorem integral_exp
    (mom : ∀ r : ℝ, |r| < π → Integrable (fun x : ℝ => exp (r*x)) μ)
    {z : ℂ} (hz : |z.re| < π) :
    Integrable (fun x : ℝ => Complex.exp (z*x)) μ := by
  simpa using integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet
    (interior_exp mom hz) 0

def strip : Set ℂ := {z | |z.im| < π}

theorem overlap_analytic
    (mom : ∀ r : ℝ, |r| < π → Integrable (fun x : ℝ => exp (r*x)) μ) :
    AnalyticOnNhd ℂ (overlap μ) strip := by
  have ho : IsOpen strip := isOpen_lt Complex.continuous_im.abs continuous_const
  have a (z : ℂ) (hz : z ∈ strip) : |(z*Complex.I).re|<π := by
    simpa [Complex.mul_re] using (show |z.im| < π from hz)
  have b (z : ℂ) (hz : z ∈ strip) : |(-z*Complex.I).re|<π := by
    simpa [Complex.mul_re] using (show |z.im| < π from hz)
  let f := fun z : ℂ => (complexMGF id μ (z*Complex.I)+complexMGF id μ (-z*Complex.I))/2
  have eq (z : ℂ) (hz : z∈strip) : f z = overlap μ z := by
    simp only [f,complexMGF,id_eq]
    rw [← integral_add (integral_exp mom (a z hz)) (integral_exp mom (b z hz)),
      ←integral_div]
    apply integral_congr_ae
    filter_upwards with x
    rw [Complex.cos]
    ring
  intro z hz
  have af : AnalyticAt ℂ f z := by
    have aa := (analyticAt_complexMGF (interior_exp mom (a z hz))).comp
      (f:=fun w : ℂ => w*Complex.I) ((analyticAt_id (𝕜:=ℂ)).mul analyticAt_const)
    have ab := (analyticAt_complexMGF (interior_exp mom (b z hz))).comp
      (f:=fun w : ℂ => -w*Complex.I) ((analyticAt_id (𝕜:=ℂ)).neg.mul analyticAt_const)
    exact (aa.add ab).div analyticAt_const (by norm_num)
  exact af.congr (Filter.eventuallyEq_of_mem (ho.mem_nhds hz) eq)

/-- Equality on the real boost line forces the cosh formula through the
imaginary segment. The regular continuation may use any connected
neighborhood inside the open strip containing the required segment. -/
theorem continued_overlap (m : ℝ) (g : ℂ → ℂ)
    (mom : ∀ r : ℝ, |r| < π → Integrable (fun x : ℝ => exp (r*x)) μ)
    {D : Set ℂ} (domain : IsPreconnected D) (inside : D ⊆ strip) (zero : (0:ℂ) ∈ D)
    (reg : AnalyticOnNhd ℂ
      (fun z : ℂ => g (-4*(m:ℂ)^2 * Complex.sinh (z/2)^2)) D)
    (line : ∀ t : ℝ, g (-4*(m:ℂ)^2*Complex.sinh ((t:ℂ)/2)^2) =
       ((∫ x : ℝ, Real.cos (t*x) ∂μ : ℝ) : ℂ))
    (y : ℝ) (iy : (y:ℂ)*Complex.I ∈ D) :
    g ((4*m^2*Real.sin (y/2)^2:ℝ):ℂ) = overlap μ ((y:ℂ)*Complex.I) ∧
    overlap μ ((y:ℂ)*Complex.I) = ((∫ x : ℝ, Real.cosh (y*x) ∂μ : ℝ) : ℂ) := by
  have ext : EqOn (fun z : ℂ => g (-4*(m:ℂ)^2 * Complex.sinh (z/2)^2)) (overlap μ) D := by
    apply reg.eqOn_of_preconnected_of_frequently_eq ((overlap_analytic mom).mono inside) domain zero
    have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · simpa only [Complex.ofReal_zero] using
          (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t hy
        exact fun h => (mem_Ioi.mp hy).ne' (Complex.ofReal_eq_zero.mp h)
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards with t
    rw [line,overlap,←integral_complex_ofReal]
    simp only [Complex.ofReal_cos,Complex.ofReal_mul]
  constructor
  · have e := ext iy
    dsimp only at e
    rw [show (y:ℂ)*Complex.I/2=((y/2:ℝ):ℂ)*Complex.I by push_cast;ring,
      Complex.sinh_mul_I,mul_pow,Complex.I_sq,←Complex.ofReal_sin] at e
    rw [←e]
    congr 1
    push_cast
    ring
  · rw [overlap,←integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with x
    rw [show (y:ℂ)*Complex.I*x=((y*x:ℝ):ℂ)*Complex.I by push_cast;ring,
      Complex.cos_mul_I,Complex.ofReal_cosh]


/-- Symmetry of the boost spectral probability supplies the negative
exponential moments, so only strictly positive heights have to be tested. -/
theorem symmetric_moments [IsProbabilityMeasure μ]
    (symm : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (mom : ∀ r : ℝ, 0 < r → r < π → Integrable (fun x : ℝ => exp (r*x)) μ)
    (r : ℝ) (hr : |r| < π) :
    Integrable (fun x : ℝ => exp (r*x)) μ := by
  rcases lt_trichotomy r 0 with neg | rfl | pos
  · rw [abs_of_neg neg] at hr
    simpa [Function.comp_def] using
      symm.integrable_comp_of_integrable (mom (-r) (neg_pos.mpr neg) hr)
  · simp
  · exact mom r pos ((le_abs_self _).trans_lt hr)

/-- Positive spectral weight away from the zero boost gives a uniform
excess above one on the entire upper half of the imaginary segment. -/
theorem strict_overlap [IsProbabilityMeasure μ]
    (symm : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (mom : ∀ r : ℝ, 0 < r → r < π → Integrable (fun x : ℝ => exp (r*x)) μ)
    (nontrivial : ¬ (∀ᵐ x ∂μ, x = 0)) :
    ∃ c : ℝ, 1 < c ∧ ∀ y : ℝ, π/2 ≤ y → y < π → c ≤ ∫ x, Real.cosh (y*x) ∂μ := by
  have hπ : 0 < π/2 := by positivity
  have hmid : π/2 < π := by linarith [pi_pos]
  have it (y : ℝ) (hy : 0<y) (hp : y < π) : Integrable (fun x => Real.cosh (y*x)) μ := by
    have hn := symmetric_moments symm mom (-y) (by rwa [abs_neg,abs_of_pos hy])
    simp only [neg_mul] at hn
    simpa only [Real.cosh_eq] using ((mom y hy hp).add hn).div_const 2
  let f := fun x : ℝ => Real.cosh (π/2*x)
  have cf : Integrable f μ := it _ hπ hmid
  refine ⟨∫ x, f x ∂μ, ?_, ?_⟩
  · have h : ∀ x, 1 ≤ f x := fun _ => Real.one_le_cosh _
    have zero : (∫ x, f x-1 ∂μ) ≠ 0 := by
      intro he
      have ae := (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.mpr (h x))
        (cf.sub (integrable_const _))).mp he
      apply nontrivial
      filter_upwards [ae] with x hx
      by_contra hn
      exact (Real.one_lt_cosh.mpr (mul_ne_zero hπ.ne' hn)).ne (sub_eq_zero.mp hx).symm
    rw [integral_sub cf (integrable_const _)] at zero
    simpa using lt_of_le_of_ne (integral_mono (integrable_const 1) cf h) (sub_ne_zero.mp zero).symm
  · intro y hy hp
    apply integral_mono cf (it _ (hπ.trans_le hy) hp)
    intro x
    dsimp only [f]
    rw [Real.cosh_le_cosh,abs_mul,abs_mul,abs_of_pos hπ,abs_of_pos (hπ.trans_le hy)]
    exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)

end UV.EditionMoment
