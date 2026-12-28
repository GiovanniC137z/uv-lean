import UV.OpticalEndpointShiftCycleTime

/-! Infinite spatial lattice and all internal lengths for one vacuum cycle. The integrated cost is linear in the occupation B. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model false)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open Hopping
theorem cycles_sigma (small:2*|M.g|<M.m) : SigmaFinite M.cycles := by
  letI:=M.strings_finite small
  unfold cycles
  infer_instance

theorem cycle_lattice (small:2*|M.g|<M.m) :
    ∃ C:ℝ,0≤C ∧ ∀ p:M.Path,M.inside p→
      (∫⁻ q,ENNReal.ofReal (M.loopPrice p q) ∂M.cycles) ≤ ENNReal.ofReal (C*M.B p) := by
  letI:=M.strings_finite small
  obtain ⟨C,c,b⟩:=M.vHop_sum
  let v:ℝ≥0∞:=M.strings univ
  let w:ℝ≥0∞:=(Measure.count (α:=Bool)) univ
  let Z:=M.T*|M.g|
  have h:0≤Z:=mul_nonneg M.ht.le (abs_nonneg _)
  have l:v≠⊤:=measure_ne_top _ _
  have r:w≠⊤:=measure_ne_top _ _
  refine ⟨Z*v.toReal*C*w.toReal,by positivity,fun p hp=>?_⟩
  calc
    _ ≤ ∫⁻ _:Bool,ENNReal.ofReal Z*v*ENNReal.ofReal C*ENNReal.ofReal (M.B p) ∂Measure.count := by
      unfold cycles
      refine (lintegral_prod_le _).trans ?_
      apply lintegral_mono
      intro i
      rw [←M.demand_total p,←lintegral_const_mul (ENNReal.ofReal Z*v*ENNReal.ofReal C)
        (M.demand_m p).ennreal_ofReal]
      refine (lintegral_prod_le _).trans ?_
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc] with t ht
      refine (lintegral_prod_le _).trans ?_
      have e:=b p hp t (Ioc_subset_Icc_self ht)
      rw [ENNReal.ofReal_mul c] at e
      rw [mul_assoc (ENNReal.ofReal Z*v)]
      refine le_trans ?_ (mul_le_mul' le_rfl e)
      rw [←lintegral_const_mul _ (measurable_of_countable _)]
      apply lintegral_mono
      intro k
      change (∫⁻ _:Tape,ENNReal.ofReal (Z*‖M.vHop p k t‖) ∂M.strings)≤_
      rw [lintegral_const,ENNReal.ofReal_mul h,ofReal_norm_eq_enorm]
      exact le_of_eq (mul_right_comm ..)
    _ = _ := by
      rw [lintegral_const,ENNReal.ofReal_mul (by positivity : 0≤Z*v.toReal*C*w.toReal),
        ENNReal.ofReal_mul (by positivity : 0≤Z*v.toReal*C),ENNReal.ofReal_mul
          (by positivity : 0≤Z*v.toReal),ENNReal.ofReal_mul h,ENNReal.ofReal_toReal l,ENNReal.ofReal_toReal r]
      exact mul_right_comm ..

theorem cycle_integral (small:2*|M.g|<M.m) :
    ∃ C:ℝ,0≤C ∧ ∀ p:M.Path,M.inside p→
      Integrable (M.loopPrice p) M.cycles ∧ (∫ q,M.loopPrice p q ∂M.cycles)≤C*M.B p := by
  obtain ⟨C,h,b⟩:=M.cycle_lattice small
  refine ⟨C,h,fun p hp=>?_⟩
  have e:=b p hp
  have i:Integrable (M.loopPrice p) M.cycles := by
    refine ⟨(M.loopPrice_m p).aestronglyMeasurable,?_⟩
    simpa only [HasFiniteIntegral,←ofReal_norm_eq_enorm,Real.norm_of_nonneg (M.loopPrice_nn p _)]
      using e.trans_lt ENNReal.ofReal_lt_top
  rw [←ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ (M.loopPrice_nn p)),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg h (M.B_nonneg p))] at e
  exact ⟨i,e⟩

end Model

end UV.OpticalMoment
