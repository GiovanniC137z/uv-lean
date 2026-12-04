import UV.RecoveredSpinResolventEndpoint
import Lean.Util.CollectAxioms

/-! The weighted norm is an increasing supremum of
continuous bounded-cutoff quadratic forms on the common radial L². -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.AdvanceCollarResonanceHeat (resonanceVacuum)
open UV.NormalSpin
open UV.Continuation.SpinEndpoint (preparedVector_measurable)
namespace UV.Continuation.SpinVacuum

local instance : MeasurableSpace RealRadialL2 := borel _
local instance : BorelSpace RealRadialL2 := ⟨rfl⟩

private theorem multiplied_memLp (V : ℝ → ℝ) (mV : Measurable V) {C : ℝ}
    (bound : ∀ᵐ r ∂radialMeasure, ‖V r‖ ≤ C) (f : RealRadialL2) :
    MemLp (fun r => V r * f r) 2 radialMeasure :=
  (Lp.memLp f).mul' (memLp_top_of_bound mV.aestronglyMeasurable C bound)

private def multLinear (V : ℝ → ℝ) (mV : Measurable V) {C : ℝ}
    (cap : ∀ᵐ r ∂radialMeasure, ‖V r‖ ≤ C) : RealRadialL2 →ₗ[ℝ] RealRadialL2 where
  toFun f := (multiplied_memLp V mV cap f).toLp _
  map_add' a b := by
    apply Lp.ext
    filter_upwards [(multiplied_memLp V mV cap (a+b)).coeFn_toLp, Lp.coeFn_add a b,
      Lp.coeFn_add ((multiplied_memLp V mV cap a).toLp _) ((multiplied_memLp V mV cap b).toLp _),
      (multiplied_memLp V mV cap a).coeFn_toLp, (multiplied_memLp V mV cap b).coeFn_toLp] with r h1 h2 h3 h4 h5
    rw [h1,h2,h3,Pi.add_apply,Pi.add_apply,h4,h5,mul_add]
  map_smul' c a := by
    apply Lp.ext
    filter_upwards [(multiplied_memLp V mV cap (c • a)).coeFn_toLp,Lp.coeFn_smul c a,
      Lp.coeFn_smul c ((multiplied_memLp V mV cap a).toLp _),
      (multiplied_memLp V mV cap a).coeFn_toLp] with r h1 h2 h3 h4
    rw [RingHom.id_apply,h1,h2,h3,Pi.smul_apply,Pi.smul_apply,h4,smul_eq_mul,smul_eq_mul]
    ring

private def multiplier (V : ℝ → ℝ) (mV : Measurable V) {C : ℝ}
    (cap : ∀ᵐ r ∂radialMeasure, ‖V r‖ ≤ C) : RealRadialL2 →L[ℝ] RealRadialL2 :=
  (multLinear V mV cap).mkContinuous C (fun f => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(multiplied_memLp V mV cap f).coeFn_toLp,cap] with r h1 h2
    rw [show multLinear V mV cap f r = V r*f r from h1,norm_mul]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

private def cutoff (Z : ℝ → ℝ) (n : ℕ) : Set ℝ := {r | Z r ≤ (n : ℝ)}

private theorem cutoff_measurable (Z : ℝ → ℝ) (hZ : Measurable Z) (n : ℕ) :
    MeasurableSet (cutoff Z n) := measurableSet_le hZ measurable_const

private def cap (Z : ℝ → ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  (cutoff Z n).indicator (fun x => sqrt (Z x)) r

private theorem cap_measurable (Z : ℝ → ℝ) (hZ : Measurable Z) (n : ℕ) :
    Measurable (cap Z n) := (Real.continuous_sqrt.measurable.comp hZ).indicator (cutoff_measurable Z hZ n)

private theorem cap_bound (Z : ℝ → ℝ) (n : ℕ) (r : ℝ) : ‖cap Z n r‖ ≤ sqrt n := by
  by_cases hr : r ∈ cutoff Z n
  · rw [cap, Set.indicator_of_mem hr, Real.norm_of_nonneg (sqrt_nonneg _)]
    exact sqrt_le_sqrt hr
  · rw [cap, Set.indicator_of_notMem hr, norm_zero]
    exact sqrt_nonneg _

private def capMap (Z : ℝ → ℝ) (hZ : Measurable Z) (n : ℕ) :
    RealRadialL2 →L[ℝ] RealRadialL2 :=
  multiplier (cap Z n) (cap_measurable Z hZ n) (Eventually.of_forall (cap_bound Z n))

private theorem capMap_coe (Z : ℝ → ℝ) (hZ : Measurable Z) (n : ℕ) (v : RealRadialL2) :
    ∀ᵐ r ∂radialMeasure, capMap Z hZ n v r = cap Z n r * v r :=
  (multiplied_memLp (cap Z n) (cap_measurable Z hZ n)
    (Eventually.of_forall (cap_bound Z n)) v).coeFn_toLp

private theorem norm_square_lintegral (v : RealRadialL2) :
    ENNReal.ofReal (‖v‖^2) = ∫⁻ r, ENNReal.ofReal ((v r)^2) ∂radialMeasure := by
  have hn : ‖v‖^2 = ∫ r, ‖v r‖^2 ∂radialMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [hn, ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v))
    (Eventually.of_forall fun _ => sq_nonneg _)]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Each truncated positive quadratic form is the literal set integral. -/
theorem cutoff_norm_square (Z : ℝ → ℝ) (hZ : Measurable Z) (n : ℕ) (v : RealRadialL2)
    (hp : ∀ᵐ r ∂radialMeasure, 0 ≤ Z r) :
    ENNReal.ofReal (‖capMap Z hZ n v‖^2) =
      ∫⁻ r in cutoff Z n, ENNReal.ofReal (Z r * (v r)^2) ∂radialMeasure := by
  rw [norm_square_lintegral, ← lintegral_indicator (cutoff_measurable Z hZ n)]
  apply lintegral_congr_ae
  filter_upwards [capMap_coe Z hZ n v, hp] with r hr hz
  rw [hr]
  by_cases hm : r ∈ cutoff Z n
  · rw [cap, Set.indicator_of_mem hm, Set.indicator_of_mem hm, mul_pow, Real.sq_sqrt hz]
  · rw [cap, Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_mul, zero_pow (by decide), ENNReal.ofReal_zero]

/-- Monotone exhaustion makes the full unbounded-weight functional
measurable without a joint choice of representatives for L² vectors. -/
theorem vacuum_eq_iSup (Z : ℝ → ℝ) (hZ : Measurable Z) (v : RealRadialL2)
    (hp : ∀ᵐ r ∂radialMeasure, 0 ≤ Z r) :
    resonanceVacuum Z v = ⨆ n : ℕ, ENNReal.ofReal (‖capMap Z hZ n v‖^2) := by
  have hm : Monotone (cutoff Z) := by
    intro i j hij r hr
    exact (show Z r ≤ (i : ℝ) from hr).trans (by exact_mod_cast hij : (i : ℝ) ≤ j)
  have hu : (⋃ n : ℕ, cutoff Z n) = univ := by
    ext r
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (Z r)
    exact ⟨n, hn.le⟩
  simp_rw [cutoff_norm_square Z hZ _ v hp]
  change (∫⁻ r, ENNReal.ofReal (Z r * (v r)^2) ∂radialMeasure) = _
  rw [← setLIntegral_univ, ← hu, setLIntegral_iUnion_of_directed _ hm.directed_le]

theorem vacuum_measurable (Z : ℝ → ℝ) (hZ : Measurable Z)
    (hp : ∀ᵐ r ∂radialMeasure, 0 ≤ Z r) {t : ℝ} (ht : 0 < t) :
    Measurable (fun ν => preparedVacuum Z t ν) := by
  unfold preparedVacuum
  simp_rw [vacuum_eq_iSup Z hZ _ hp]
  exact Measurable.iSup (fun n =>
    (((capMap Z hZ n).continuous.measurable.comp (preparedVector_measurable ht)).norm.pow_const 2).ennreal_ofReal)

end UV.Continuation.SpinVacuum
