import UV.ContinueSeamSelectionPath

/-! The other seam metric adds the constant charged-pair energy. Its
positive propagation factor preserves every finite and infinite moment
of the original neutral radial history, including the physical tenth
moment on the constructed continuous neutral slab. -/

noncomputable section

namespace UV.SeamAngular

open Real MeasureTheory Set Filter ProbabilityTheory
open UV.OpticalPairVolume UV.SeamResummed UV.NeutralTipCharge UV.NeutralTipPair
open scoped ENNReal Topology
open private after_cost_measurable from UV.NeutralTipLatticePath

def seamConstantPairWeight (q : ℤ) (T s : ℝ) : ℝ := exp (-(2 * (q : ℝ) ^ 2) * (T - s))

/-- The positive propagation factor on the bounded slab leaves the
integrability class of every measurable scalar observable unchanged. -/
theorem seam_constant_potential_integrable_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (q : ℤ) {T : ℝ} (s : Ω → ℝ) (ms : Measurable s)
    (hs : ∀ᵐ z ∂μ, s z ∈ Icc 0 T) (F : Ω → ℝ) (mF : Measurable F) :
    Integrable F (μ.withDensity fun z => ENNReal.ofReal (seamConstantPairWeight q T (s z))) ↔
      Integrable F μ := by
  let w (z : Ω) := seamConstantPairWeight q T (s z)
  let c := exp (-(2 * (q : ℝ) ^ 2) * T)
  have hc : 0 < c := exp_pos _
  have mw : Measurable w := by unfold w seamConstantPairWeight; fun_prop
  have hw (z : Ω) : 0 < w z := exp_pos _
  have hb : ∀ᵐ z ∂μ, c ≤ w z ∧ w z ≤ 1 := by
    filter_upwards [hs] with z hz
    have he : 0 ≤ 2 * (q : ℝ) ^ 2 := by positivity
    refine ⟨exp_le_exp.mpr ?_, exp_le_one_iff.mpr ?_⟩
    · exact mul_le_mul_of_nonpos_left (sub_le_self T hz.1) (neg_nonpos.mpr he)
    · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he) (sub_nonneg.mpr hz.2)
  rw [integrable_withDensity_iff_integrable_smul₀' mw.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have req : (fun x => (ENNReal.ofReal (w x)).toReal • F x) = fun x => w x * F x := by
    funext z
    rw [ENNReal.toReal_ofReal (hw z).le, smul_eq_mul]
  change Integrable (fun x => (ENNReal.ofReal (w x)).toReal • F x) μ ↔ _
  rw [req]
  constructor
  · intro hi
    apply (hi.norm.const_mul c⁻¹).mono' mF.aestronglyMeasurable
    filter_upwards [hb] with z hz
    rw [norm_mul, Real.norm_of_nonneg (hw z).le, ← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv_mul₀ hc).mpr hz.1)
  · intro hi
    apply hi.norm.mono' (mw.mul mF).aestronglyMeasurable
    filter_upwards [hb] with z hz
    rw [norm_mul, Real.norm_of_nonneg (hw z).le]
    exact mul_le_of_le_one_left (norm_nonneg _) hz.2

set_option maxHeartbeats 600000 in
/-- In the actual constructed neutral moving law, the constant angular
pair cost retains all four proved lower moments and the divergent tenth
moment. Finiteness through nine is equivalent to the corresponding
ninth moment of the full evolving Coulomb energy. -/
theorem seam_neutral_constant_pair_moments {T κ m : ℝ} (hT : 0 < T) (hk : 0 < κ) (hm : 0 < m)
    (q : ℤ) (b : CellBasis) :
    let μ := neutralContinuousHopLaw m κ hT
    let ν := μ.withDensity fun p => ENNReal.ofReal (seamConstantPairWeight q T p.1)
    let X := @cellTimedCost T b
    let G := @latticeCostAfter T (reciprocalCell b) (boxVolume b)
    (∀ e : ℝ, Integrable (fun p => exp (-(e ^ 2 * X p))) ν) ∧
      (∀ n : ℕ, n ≤ 4 → Integrable (fun p => X p ^ n) ν) ∧
      (¬ Integrable (fun p => X p ^ 10) ν) ∧
      ((∀ n : ℕ, n ≤ 9 → Integrable (fun p => X p ^ n) ν) ↔ Integrable (fun p => G p ^ 9) ν) := by
  intro μ ν X G
  letI := neutral_continuous_radial_probability hT
  letI := heat_step_probability hk
  letI := slab_time_probability hm hT
  letI : IsProbabilityMeasure μ := neutral_continuous_hop_probability hT hk hm
  have hf : μ.map Prod.fst = slabTimeLaw m T := by
    unfold μ neutralContinuousHopLaw
    exact Measure.fst_compProd _ _
  have ht' : ∀ᵐ p ∂μ, p.1 ∈ Icc (0 : ℝ) T := by
    have h := ae_slab_time hm hT
    rw [← hf] at h
    exact (ae_map_iff measurable_fst.aemeasurable (measurableSet_Ioc)).mp h |>.mono fun _ hs => ⟨hs.1.le, hs.2⟩
  have mX : Measurable X := seam_physical_hop_cost_measurable hT.le _ _
  have mG : Measurable G := after_cost_measurable hT.le _ _
  have eq (F : ℝ × NeutralHopSample T → ℝ) (mF : Measurable F) : Integrable F ν ↔ Integrable F μ :=
    seam_constant_potential_integrable_iff μ q Prod.fst measurable_fst ht' F mF
  have h := neutral_continuous_charge_moments hT hk hm b
  refine ⟨fun e => (eq _ ((measurable_const.mul mX).neg.exp)).2 (h.1 e).1,
    fun n hn => (eq _ (mX.pow_const n)).2 (h.2.1 n hn), ?_, ?_⟩
  · exact fun hi => h.2.2.1 ((eq _ (mX.pow_const 10)).1 hi)
  · constructor
    · intro hI
      apply (eq _ (mG.pow_const 9)).2
      exact h.2.2.2.mp (fun n hn => (eq _ (mX.pow_const n)).1 (hI n hn))
    · intro hi n hn
      apply (eq _ (mX.pow_const n)).2
      exact h.2.2.2.mpr ((eq _ (mG.pow_const 9)).1 hi) n hn

end UV.SeamAngular
