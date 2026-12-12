import UV.CarrierQuarticShift

/-! The two limits of the translated quartic interaction after averaging
over the original random field. No sample-independent fourth-moment
bound on the field is needed. -/

noncomputable section
namespace UV.CarrierTilt
open MeasureTheory Filter Real Set
open scoped Topology

variable {Ω : Type*}

/-- The spatial quartic interaction evaluated at a translated field. -/
def shiftedWeight (ρ : Measure OSFourSpace) (lam : ℝ) (Y : Ω → OSFourSpace → ℝ)
    (u : OSFourSpace → ℝ) (z : Ω) :=
  Real.exp (-lam*(∫ x, (Y z x + u x)^4 ∂ρ))

variable [MeasurableSpace Ω] {ρ : Measure OSFourSpace}
  {Y : Ω → OSFourSpace → ℝ} {u : OSFourSpace → ℝ}

theorem shiftedWeight_measurable [IsFiniteMeasure ρ] (mY : Measurable (Function.uncurry Y))
    (mu : Measurable u) (lam : ℝ) : Measurable (shiftedWeight ρ lam Y u) := by
  have m : Measurable (fun p : Ω × OSFourSpace => (Y p.1 p.2 + u p.2)^4) :=
    (mY.add (mu.comp measurable_snd)).pow_const _
  exact (measurable_const.mul
    (m.stronglyMeasurable.integral_prod_right' (ν:=ρ)).measurable).exp

omit [MeasurableSpace Ω] in
theorem shiftedWeight_norm_le_one {lam : ℝ} (hl : 0<lam) (z : Ω) :
    ‖shiftedWeight ρ lam Y u z‖≤1 := by
  unfold shiftedWeight
  rw [Real.norm_of_nonneg (exp_nonneg _),exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) (integral_nonneg fun _ => by positivity)

theorem shiftedWeight_integrable [IsFiniteMeasure ρ] (mY : Measurable (Function.uncurry Y))
    (mu : Measurable u) {lam : ℝ} (hl : 0<lam) {μ : Measure Ω} [IsFiniteMeasure μ] :
    Integrable (shiftedWeight ρ lam Y u) μ :=
  Integrable.of_bound (C:=1) (shiftedWeight_measurable mY mu lam).aestronglyMeasurable
    (.of_forall (shiftedWeight_norm_le_one hl))

theorem shiftedWeight_average_pos [IsFiniteMeasure ρ] (mY : Measurable (Function.uncurry Y))
    (mu : Measurable u) {lam : ℝ} (hl : 0<lam) {μ : Measure Ω} [IsProbabilityMeasure μ] :
    0 < ∫ z, shiftedWeight ρ lam Y u z ∂μ := by
  apply (integral_pos_iff_support_of_nonneg (fun _ => exp_nonneg _)
    (shiftedWeight_integrable mY mu hl)).mpr
  change 0 < μ (Function.support (shiftedWeight ρ lam Y u))
  rw [show Function.support (shiftedWeight ρ lam Y u) = univ from
    eq_univ_of_forall fun _ => (exp_pos _).ne',measure_univ]
  exact zero_lt_one

/-- Averaging preserves both quartic action limits, with arbitrary
dependence among the field values. The unshifted expectation is positive. -/
theorem quartic_average_limits {μ : Measure Ω} [IsProbabilityMeasure μ]
    [IsFiniteMeasure ρ] [NeZero ρ]
    {d : OSFourSpace → ℝ} {v w : ℕ → OSFourSpace → ℝ} {B lam s : ℝ}
    (md : Measurable d) (hd : ∀ᵐ x ∂ρ, 0 < d x ∧ d x ≤ B)
    (mY : Measurable (Function.uncurry Y)) (iY : ∀ᵐ z ∂μ, Integrable (fun x => Y z x ^ 4) ρ)
    (mv : ∀ n, Measurable (v n)) (mw : ∀ n, Measurable (w n))
    (approx : ∀ n : ℕ, ∀ᵐ x ∂ρ, |v n x - ((n:ℝ)+1)*d x| ≤ 1/((n:ℝ)+1) ∧
      |w n x - ((n:ℝ)+1)*d x| ≤ 1/((n:ℝ)+1))
    (hl : 0 < lam) (hs : |s| = 1) :
    Tendsto (fun n => ∫ z, shiftedWeight ρ lam Y (fun x => s*(v n x + w n x)) z ∂μ)
      atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ z, shiftedWeight ρ lam Y (fun x => s*(v n x - w n x)) z ∂μ)
      atTop (𝓝 (∫ z, shiftedWeight ρ lam Y 0 z ∂μ)) := by
  have my (z : Ω) : Measurable (Y z) :=
    mY.comp (measurable_const.prodMk measurable_id)
  have avg (a : ℕ → OSFourSpace → ℝ) (ma : ∀ n, Measurable (a n)) (f : Ω → ℝ)
      (lim : ∀ᵐ z ∂μ,Tendsto (fun n => shiftedWeight ρ lam Y (a n) z) atTop (𝓝 (f z))) :
      Tendsto (fun n => ∫ z,shiftedWeight ρ lam Y (a n) z ∂μ) atTop (𝓝 (∫ z,f z ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (shiftedWeight_measurable mY (ma n) lam).aestronglyMeasurable)
      (integrable_const _) (fun _ => .of_forall (shiftedWeight_norm_le_one hl)) lim
  constructor
  · have lim := avg (fun n x => s*(v n x + w n x))
      (fun n => measurable_const.mul ((mv n).add (mw n))) (fun _ => 0)
      (iY.mono fun z hz => (quartic_shift_limits md hd (my z) hz mv mw approx hl hs).1)
    simpa only [integral_zero] using lim
  · apply avg _ (fun n => measurable_const.mul ((mv n).sub (mw n)))
    filter_upwards [iY] with z hz
    simpa only [shiftedWeight,Pi.zero_apply,add_zero] using
      (quartic_shift_limits md hd (my z) hz mv mw approx hl hs).2

end UV.CarrierTilt
