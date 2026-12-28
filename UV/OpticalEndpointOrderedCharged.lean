import UV.OpticalEndpointOrderedMeasurable

/-! The original charged preparation absorbs every fixed exponential of the occupation cost. This is an estimate on the full joint measure and requires no independence between hop times. -/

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
variable {j:Gap.Sector} {a:Free j} (f:Hopping.Profile a)
theorem charge_exp (A:ℝ) :
    Integrable (fun p=>exp (A*M.B p)) (f.charged M.ht) := by
  rw [Profile.charged,integrable_withDensity_iff_integrable_smul'
    (f.density_m M.ht).ennreal_ofReal (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  have jj:0<(j.val:ℝ)^2:=sq_pos_of_ne_zero (by exact_mod_cast j.property)
  have z:=M.control_two jj A 0 0
  have m:Measurable (fun p:M.Path=>(ENNReal.ofReal (f.density p)).toReal • exp (A*M.B p)):=
    (f.density_m M.ht).ennreal_ofReal.ennreal_toReal.smul (M.moving_B_m.const_mul _).exp
  refine ((z.integrable (by norm_num)).const_mul (exp (M.T*(a.e-energy))*f.C^2)).mono'
    m.aestronglyMeasurable (ae_of_all _ fun p=>?_ )
  have h:0≤f.density p:=f.density_nn M.ht p
  rw [ENNReal.toReal_ofReal h,smul_eq_mul,Real.norm_of_nonneg (mul_nonneg h (exp_nonneg _))]
  have u:f.f (p.val 0)*f.f (p.val M.T)≤f.C^2:=by
    rw [sq]
    exact mul_le_mul (f.cap _).2 (f.cap _).2 (f.cap _).1 ((f.cap 0).1.trans (f.cap 0).2)
  have he:M.control A 0 ((j.val:ℝ)^2) 0 p=exp (-Hopping.penalty j p)*exp (A*M.B p):=by
    rw [control,ledger,pow_zero,one_mul,zero_mul,add_zero,←exp_add,sub_eq_add_neg,add_comm]
    rfl
  rw [he,Profile.density,Profile.endWeight,Profile.incoming]
  calc
    _ = exp (M.T*(a.e-energy))*(f.f (p.val 0)*f.f (p.val M.T))*
        (exp (-Hopping.penalty j p)*exp (A*M.B p)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u (exp_nonneg _)) (by positivity)

variable {Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (F:M.Path × Ω→Flux) (h:flux_m F) (small:2*|M.g|<M.m)

include h small in
theorem charged_partition (e:ℝ) :
    let ρ:=(f.charged M.ht).prod μ
    let Z:=fun x:M.Path × Ω=>M.realPartition x.1 (F x) e
    Integrable Z ρ ∧ 0<∫ x,Z x ∂ρ := by
  intro ρ Z
  obtain ⟨C,_,b⟩:=M.partition_b small
  have i:Integrable Z ρ:=((M.charge_exp f C).comp_fst μ).mono'
    (M.partition_m small measurable_fst h measurable_const).aestronglyMeasurable
    (ae_of_all _ fun x=>b x.1 (F x) e)
  have z:∀ᵐ x ∂ρ,0<Z x:=by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν:=μ)).ae (M.charged_wall f)] with x c
    exact M.partition_pos _ c _ _
  refine ⟨i,(integral_pos_iff_support_of_nonneg_ae (z.mono fun _ a=>a.le) i).mpr ?_⟩
  have u:Function.support Z=ᵐ[ρ] (Set.univ:Set (M.Path × Ω)):=by
    filter_upwards [z] with x b
    exact propext (iff_of_true b.ne' (mem_univ x))
  rw [measure_congr u]
  rw [measure_univ]
  exact zero_lt_one

end Model

end UV.OpticalMoment
