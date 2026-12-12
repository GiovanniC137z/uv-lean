import UV.SpinGapUnique
import UV.SpinGapTrace

/-! Time measurability of the weighted spin trace.
A fixed scalar radial eigenbasis supplies square-integrable weighted
test columns. Moving the real weight to those columns gives continuous
matrix elements on the positive time interval. Parseval and nonnegative
sums give measurability with no operator-norm continuity hypothesis. -/

noncomputable section
open Real Set Filter MeasureTheory
open UV.CollarEigenmode UV.ExpandedRadialOperator
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped ContDiff Topology

namespace UV.SpinGap
open UV.ContinueCollarHSIdentity (weightedCollarMultiplier weighted_collar_multiplier_norm_sq collarHSSq)
open UV.FurtherBoundaryCollar (stretched_exponential_absorbs_power stretched_exponential_integrableOn)
open scoped ENNReal
open scoped InnerProductSpace

abbrev ShortTime := Ioc (0:ℝ) 1

theorem complexify_continuous {ν β m : ℝ} {s : Fin 2}
    (hp : ∀ r ∈ Ioo (0:ℝ) 1, 0 < shiftedPotential ν β m s r)
    {H : ℝ → RealRadialL2 →L[ℝ] RealRadialL2}
    (hH : PauliHeat ν β m s H) (x : ComplexRadialL2) :
    Continuous (fun t : ShortTime => complexify (H t) x) := by
  obtain ⟨K,hK,ι,b,r,hr,rfl⟩ := pauli_heat_exists hp
  have h (v : RealRadialL2) : Continuous (fun t : ShortTime => complexEmbed (H t v)) := by
    apply (complexEmbed.continuous.comp
      ((spectralHeat_continuous b r hr v).comp continuous_subtype_val)).congr
    intro t
    rw [pauli_heat_unique hp hH hK t.property.1]
    rfl
  exact (h (realPart x)).add ((h (imagPart x)).const_smul Complex.I)

theorem continuous_weighted_entry (F : ℝ → ℝ)
    (H : ℝ → RealRadialL2 →L[ℝ] RealRadialL2)
    (A : ℝ → ModeOperator) (x y : ComplexRadialL2)
    (hH : Continuous (fun t : ShortTime => complexify (H t) x))
    (hA : ∀ t ∈ Ioc (0:ℝ) 1, ∀ᵐ r ∂radialMeasure,
      A t x r = weightedCollarMultiplier F t r * complexify (H t) x r)
    (hy : MemLp (fun r => (sqrt (F r) : ℂ) * y r) 2 radialMeasure) :
    Continuous (fun t : ShortTime => ⟪y,A t x⟫_ℂ) := by
  let v := hy.toLp _
  have hi : Continuous (fun t : ShortTime => ((2:ℝ)*t.val)⁻¹) :=
    (continuous_const.mul continuous_subtype_val).inv₀
      (fun t => (mul_pos (by norm_num) t.property.1).ne')
  apply (((gaussianRadialVector_continuous v).comp hi).inner (𝕜:=ℂ) hH).congr
  intro t
  change ⟪gaussianRadialVector v ((2*t.val)⁻¹),complexify (H t) x⟫_ℂ = _
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [gaussianRadialVector_time_coe v t.property.1,
    hA _ t.property,hy.coeFn_toLp] with r hg ha hv
  change v r = _ at hv
  rw [hg,ha,hv]
  have he : (exp (-r^2/(2*t.val)) : ℂ) * ((sqrt (F r) : ℂ) * y r) =
      weightedCollarMultiplier F t r * y r := by
    unfold weightedCollarMultiplier
    push_cast
    ring
  rw [he]
  change ⟪weightedCollarMultiplier F t r • y r,complexify (H t) x r⟫_ℂ =
    ⟪y r,weightedCollarMultiplier F t r • complexify (H t) x r⟫_ℂ
  rw [inner_smul_left,inner_smul_right,weightedCollarMultiplier,Complex.conj_ofReal,mul_comm]

theorem measurable_mode_trace {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ RealRadialL2)
    (F : ℝ → ℝ) (H : ℝ → RealRadialL2 →L[ℝ] RealRadialL2)
    (A : ℝ → ModeOperator)
    (hH : ∀ x, Continuous (fun t : ShortTime => complexify (H t) x))
    (hA : ∀ t ∈ Ioc (0:ℝ) 1, ∀ x, ∀ᵐ r ∂radialMeasure,
      A t x r = weightedCollarMultiplier F t r * complexify (H t) x r)
    (hB : ∀ i, MemLp (fun r => (sqrt (F r) : ℂ) * complexRadialBasis b i r) 2 radialMeasure) :
    Measurable (fun t : ShortTime => collarHSSq (complexRadialBasis b) (A t)) := by
  let B := complexRadialBasis b
  unfold collarHSSq
  apply Measurable.ennreal_tsum
  intro i
  have he (t : ShortTime) : ENNReal.ofReal (‖A t (B i)‖^2) =
      ∑' j, ENNReal.ofReal (‖⟪B j,A t (B i)⟫_ℂ‖^2) := by
    have h : HasSum (fun j => ‖⟪B j,A t (B i)⟫_ℂ‖^2) (‖A t (B i)‖^2) := by
      simpa only [HilbertBasis.repr_apply_apply,ENNReal.toReal_ofNat,Real.rpow_two,
        LinearIsometryEquiv.norm_map] using
        lp.hasSum_norm (p:=2) (by norm_num) (B.repr (A t (B i)))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg _) h.summable,h.tsum_eq]
  change Measurable (fun t : ShortTime => ENNReal.ofReal (‖A t (B i)‖^2))
  simp_rw [he]
  apply Measurable.ennreal_tsum
  intro j
  exact ((continuous_weighted_entry F H A (B i) (B j) (hH _) (fun t ht => hA t ht _)
    (hB j)).norm.pow 2).measurable.ennreal_ofReal

end UV.SpinGap
