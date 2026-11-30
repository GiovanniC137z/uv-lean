import UV.HeatLinkPhotonSource
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Smooth dependence on real charge of the Wilson interval phase
in the strong Lᵖ norm, including the phase marks of every order. -/
noncomputable section
namespace UV.WilsonCharge
open Real MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1≤p)]

private def generator (x : ℝ) : ℂ := -Complex.I*(x:ℂ)
def phaseMark (j : ℕ) (e x : ℝ) := (generator x)^j * Complex.exp ((e:ℂ)*generator x)

private theorem norm_generator (x : ℝ) : ‖generator x‖=|x| := by simp [generator]
private theorem norm_phase (x e : ℝ) : ‖Complex.exp ((e:ℂ)*generator x)‖=1 := by
  simp [Complex.norm_exp,generator,Complex.mul_re,Complex.mul_im]

theorem phase_mark_norm (j : ℕ) (e x : ℝ) : ‖phaseMark j e x‖=|x|^j := by
  rw [phaseMark,norm_mul,norm_pow,norm_generator,norm_phase,mul_one]

private theorem imaginary_remainder (x h : ℝ) :
    let z := (h:ℂ)*generator x
    ‖Complex.exp z-1-z‖ ≤ 3*‖z‖^2 := by
  intro z
  by_cases small : ‖z‖≤1
  · exact (Complex.norm_exp_sub_one_sub_id_le small).trans (by nlinarith only [sq_nonneg ‖z‖])
  · have h1 := (norm_sub_le (Complex.exp z) (1:ℂ))
    rw [show ‖Complex.exp z‖=1 from norm_phase x h,norm_one] at h1
    have h2 := norm_sub_le (Complex.exp z-1) z
    have large := le_of_not_ge small
    nlinarith only [h1,h2,large,mul_nonneg (sub_nonneg.mpr large) (norm_nonneg z),sq_nonneg (‖z‖-1)]

/-- Pointwise Taylor error, uniform in the background real charge. -/
theorem marked_charge_remainder (n : ℕ) (e h x : ℝ) :
    ‖phaseMark n (e+h) x-phaseMark n e x-h • phaseMark (n+1) e x‖ ≤
      (3*|h|^2)*|x|^(n+2) := by
  let z := (h:ℂ)*generator x
  have eq : phaseMark n (e+h) x-phaseMark n e x-h • phaseMark (n+1) e x =
      phaseMark n e x*(Complex.exp z-1-z) := by
    simp only [phaseMark,Complex.ofReal_add,add_mul,Complex.exp_add,pow_succ,Complex.real_smul,z]
    ring
  rw [eq,norm_mul,phase_mark_norm]
  apply (mul_le_mul_of_nonneg_left (imaginary_remainder x h) (pow_nonneg (abs_nonneg x) n)).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_generator,pow_add]
  ring_nf
  rfl

omit [Fact (1≤p)] in
private theorem mem_mark {X : Ω→ℝ} (hX : Measurable X) (mom : ∀ n : ℕ,MemLp (fun y => |X y|^n) p μ)
    (n : ℕ) (e : ℝ) : MemLp (fun y => phaseMark n e (X y)) p μ := by
  apply (mom n).mono' (by unfold phaseMark generator; fun_prop)
  exact .of_forall fun y => (phase_mark_norm ..).le

def phaseLp {X : Ω→ℝ} (hX : Measurable X) (mom : ∀ n : ℕ,MemLp (fun y => |X y|^n) p μ) (n : ℕ) (e : ℝ) : Lp ℂ p μ :=
  (mem_mark hX mom n e).toLp (fun y => phaseMark n e (X y))

/-- Every mark differentiates in strong Lᵖ, with the same sample X
in the derivative as in the original Wilson phase. -/
theorem charge_derivative {X : Ω→ℝ} (hX : Measurable X) (mom : ∀ n : ℕ,MemLp (fun y => |X y|^n) p μ)
    (n : ℕ) (e : ℝ) : HasDerivAt (phaseLp hX mom n) (phaseLp hX mom (n+1) e) e := by
  let G := (mom (n+2)).toLp _
  let F := phaseLp hX mom
  have rep (i : ℕ) (t : ℝ) : ⇑(F i t) =ᵐ[μ] fun y => phaseMark i t (X y) := (mem_mark hX mom i t).coeFn_toLp
  have bd (y : ℝ) : ‖F n y-F n e-(y-e) • F (n+1) e‖ ≤ (3*|y-e|^2)*‖G‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (F n y-F n e) ((y-e) • F (n+1) e),Lp.coeFn_sub (F n y) (F n e),
      Lp.coeFn_smul (y-e) (F (n+1) e),rep n y,rep n e,rep (n+1) e,(mom (n+2)).coeFn_toLp] with sample h1 h2 h3 h4 h5 h6 h7
    change _ ≤ _*‖(G:Ω→ℝ) sample‖
    rw [h1,Pi.sub_apply,h2,Pi.sub_apply,h3,Pi.smul_apply,h4,h5,h6,h7,Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    simpa only [add_sub_cancel] using marked_charge_remainder n e (y-e) (X sample)
  apply hasDerivAt_iff_tendsto.mpr
  have tail : Tendsto (fun y : ℝ => |y-e| * (3*‖G‖)) (𝓝 e) (𝓝 0) := by
    have C : Continuous (fun y : ℝ => |y-e| * (3*‖G‖)) := by fun_prop
    simpa using (C.continuousAt (x:=e)).tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tail (fun y => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
  intro y
  change ‖y-e‖⁻¹ * ‖F n y-F n e-(y-e) • F (n+1) e‖ ≤ |y-e| * (3*‖G‖)
  rw [Real.norm_eq_abs]
  by_cases h : y=e
  · simp [h]
  · have hne := abs_ne_zero.mpr (sub_ne_zero.mpr h)
    apply (mul_le_mul_of_nonneg_left (bd y) (inv_nonneg.mpr (abs_nonneg _))).trans_eq
    field_simp [hne]

theorem smooth_wilson_phase {X : Ω→ℝ} (hX : Measurable X)
    (mom : ∀ n : ℕ,MemLp (fun y => |X y|^n) p μ) :
    ContDiff ℝ (⊤:ℕ∞) (phaseLp hX mom 0) ∧
      ∀ n : ℕ,iteratedDeriv n (phaseLp hX mom 0) = phaseLp hX mom n := by
  have derivs (n : ℕ) : iteratedDeriv n (phaseLp hX mom 0)=phaseLp hX mom n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ,ih]
      exact funext fun e => (charge_derivative hX mom n e).deriv
  refine ⟨contDiff_iff_iteratedDeriv.mpr ⟨fun n _ => ?_,fun n _ => ?_⟩,derivs⟩
  · rw [derivs]; exact continuous_iff_continuousAt.mpr fun e => (charge_derivative hX mom n e).continuousAt
  · rw [derivs]; exact fun e => (charge_derivative hX mom n e).differentiableAt

omit [Fact (1≤p)] in
/-- A centered Gaussian interval of arbitrary variance, including variance
zero, has all the required moments in every finite Lᵖ. -/
theorem gaussian_interval_moments {X : Ω→ℝ} {v : ℝ≥0}
    (law : MeasurePreserving X μ (gaussianReal 0 v)) (hp : p≠∞) (n : ℕ) :
    MemLp (fun y => |X y|^n) p μ := by
  have g (q : ℝ≥0∞) (hq : q≠∞) : MemLp X q μ := (memLp_id_gaussianReal' q hq).comp_measurePreserving law
  cases n with
  | zero =>
    haveI : IsProbabilityMeasure (μ.map X) := law.map_eq ▸ inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 v))
    haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_of_map law.measurable.aemeasurable
    simpa only [pow_zero] using memLp_const (μ:=μ) (p:=p) (1:ℝ)
  | succ n =>
    have hn : ((n+1:ℕ):ℝ≥0∞)≠0 := by exact_mod_cast Nat.succ_ne_zero n
    have hf : ((n+1:ℕ):ℝ≥0∞)≠∞ := ENNReal.natCast_ne_top _
    have h := (g (p*((n+1:ℕ):ℝ≥0∞)) (ENNReal.mul_ne_top hp hf)).norm_rpow_div ((n+1:ℕ):ℝ≥0∞)
    simpa only [ENNReal.toReal_natCast,Real.rpow_natCast,Real.norm_eq_abs,ENNReal.mul_div_cancel_right hn hf] using h



private theorem standard_scale (v : ℝ≥0) :
    MeasurePreserving (fun x : ℝ => sqrt v*x) (gaussianReal 0 1) (gaussianReal 0 v) := by
  constructor
  · fun_prop
  · rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    ext
    exact sq_sqrt v.coe_nonneg

omit [Fact (1≤p)] in
/-- The conditional Lᵖ norm of the jth phase derivative is the standard
normal moment times the jth power of the standard deviation. This
includes a degenerate interval and the unmarked phase at j=0. -/
theorem gaussian_marked_norm {X : Ω→ℝ} {v : ℝ≥0} (law : MeasurePreserving X μ (gaussianReal 0 v))
    (hp : p≠∞) (n : ℕ) (e : ℝ) :
    ‖phaseLp law.measurable (gaussian_interval_moments law hp) n e‖ =
      (sqrt (v:ℝ))^n * (eLpNorm (fun x : ℝ => |x|^n) p (gaussianReal 0 1)).toReal := by
  let F := fun x : ℝ => |x|^n
  have meas : Measurable F := by dsimp [F]; fun_prop
  have eq : eLpNorm (fun y => phaseMark n e (X y)) p μ = eLpNorm (F ∘ X) p μ := by
    apply eLpNorm_congr_norm_ae
    filter_upwards with y
    rw [phase_mark_norm]
    exact (Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) n)).symm
  have changevar := eLpNorm_comp_measurePreserving (p:=p) meas.aestronglyMeasurable (standard_scale v)
  have factor : (F ∘ fun x : ℝ => sqrt v*x) = (sqrt (v:ℝ))^n • F := by
    funext x
    change |sqrt v*x|^n=(sqrt (v:ℝ))^n*|x|^n
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _),mul_pow]
  rw [phaseLp,Lp.norm_toLp,eq,eLpNorm_comp_measurePreserving meas.aestronglyMeasurable law,
    ←changevar,factor,eLpNorm_const_smul,ENNReal.toReal_mul,toReal_enorm,Real.norm_of_nonneg (pow_nonneg (sqrt_nonneg _) n)]



/-- A conditional Gaussian moment can be integrated over the geometry
and the spatial insertion after scaling by its own variance. -/
theorem gaussian_absolute_moment {X : Ω→ℝ} {v : ℝ≥0} (law : MeasurePreserving X μ (gaussianReal 0 v)) (s : ℝ) :
    (∫ y,|X y|^s ∂μ) = (sqrt (v:ℝ))^s*(∫ x : ℝ,|x|^s ∂gaussianReal 0 1) := by
  let F := fun x : ℝ => |x|^s
  have hF : Measurable F := by dsimp [F]; fun_prop
  calc
    _ = ∫ x,F x ∂(μ.map X) := (integral_map law.measurable.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ x,F x ∂(gaussianReal 0 v) := by rw [law.map_eq]
    _ = ∫ x,F (sqrt v*x) ∂(gaussianReal 0 1) := by
      rw [←(standard_scale v).map_eq,integral_map (standard_scale v).measurable.aemeasurable hF.aestronglyMeasurable]
    _ = _ := by simp only [F,abs_mul,abs_of_nonneg (sqrt_nonneg _),mul_rpow (sqrt_nonneg _) (abs_nonneg _),integral_const_mul]

/-- Fiberwise centered Gaussian interval laws give strong derivatives
of all orders on the joint geometry, spatial and photon sample space.
The return law need only integrate the conditional variance powers. -/
theorem mixed_interval_moments {S : Type*} [MeasurableSpace S] {ν : Measure S} [SFinite μ]
    {X : S×Ω→ℝ} (hX : Measurable X) (v : S→ℝ≥0)
    (law : ∀ᵐ t ∂ν, MeasurePreserving (fun y => X (t,y)) μ (gaussianReal 0 (v t)))
    (hp : p≠∞) (budget : ∀ n : ℕ, Integrable (fun t => (sqrt (v t:ℝ))^((n:ℝ)*p.toReal)) ν)
    (n : ℕ) : MemLp (fun z => |X z|^n) p (ν.prod μ) := by
  have p0 : p≠0 := (lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞)<1) Fact.out).ne'
  let s := (n:ℝ)*p.toReal
  have normId (x : ℝ) : ‖|x|^n‖^p.toReal=|x|^s := by
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg x) _),←Real.rpow_natCast,←rpow_mul (abs_nonneg _)]
  apply (integrable_norm_rpow_iff (by fun_prop) p0 hp).mp
  simp only [normId]
  apply (integrable_prod_iff (show Measurable (fun z => |X z|^s) by fun_prop).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [law] with t ht
    have mem := gaussian_interval_moments ht hp n
    have i := (integrable_norm_rpow_iff mem.1 p0 hp).mpr mem
    simpa only [normId] using i
  · apply ((budget n).mul_const (∫ x : ℝ,|x|^s ∂gaussianReal 0 1)).congr
    filter_upwards [law] with t ht
    simp only [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
    exact (gaussian_absolute_moment ht s).symm


/-- Differentiating the spatial average of a measured Wilson interval
preserves the same sample in every phase mark. -/
theorem phase_mean_derivative {X : Ω→ℝ} (hX : Measurable X)
    (mom : ∀ n : ℕ,MemLp (fun y => |X y|^n) 1 μ) (n : ℕ) (e : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ y,phaseMark n t (X y) ∂μ)
      (∫ y,phaseMark (n+1) e (X y) ∂μ) e := by
  let I : Lp ℂ 1 μ →L[ℝ] ℂ := L1.integralCLM
  have mean (j : ℕ) (t : ℝ) : I (phaseLp hX mom j t) = ∫ y,phaseMark j t (X y) ∂μ := by
    rw [show I (phaseLp hX mom j t)=L1.integral (phaseLp hX mom j t) from (L1.integral_eq _).symm,L1.integral_eq_integral]
    exact integral_congr_ae (mem_mark hX mom j t).coeFn_toLp
  have h := I.hasFDerivAt.comp_hasDerivAt e (charge_derivative hX mom n e)
  change HasDerivAt (fun t => I (phaseLp hX mom n t)) (I (phaseLp hX mom (n+1) e)) e at h
  simpa only [mean] using h

end UV.WilsonCharge
