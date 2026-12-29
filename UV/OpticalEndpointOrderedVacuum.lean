import UV.OpticalEndpointOrderedSample

/-! The common zero-electric-order reference is exactly the field average at zero charge. It has strictly positive real mass for each admissible preparation. -/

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
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open Hopping
open UV.FixedShell (Term Coeff)
open UV.FixedShell.Coeff
variable (R:M.SlabState) (small:2*|M.g|<M.m)


def timeVacuum : Term where
  base:=M.Path
  μ:=R.ρ
  val p:=(M.background p:ℂ)

include small in
theorem background_integrable : Integrable M.background R.ρ := by
  obtain ⟨C,_,b⟩:=M.partition_b small
  have j:(∫⁻ p,ENNReal.ofReal (exp (C*M.B p)) ∂R.ρ)<⊤:=by
    simpa only [M.pay_one,mul_one] using R.paid Power.unit C
  refine ⟨(M.background_m small).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  exact lt_of_le_of_lt (lintegral_mono fun p=>ENNReal.ofReal_le_ofReal (b p noField 0)) j

include small in
theorem time_vacuum_good : (M.timeVacuum R).good := (M.background_integrable R small).ofReal

include small in
theorem time_vacuum_value :
    (M.timeVacuum R).value=((∫ p,M.background p ∂R.ρ:ℝ):ℂ) ∧
    0<(M.timeVacuum R).value.re ∧ (M.timeVacuum R).value.im=0 := by
  have eq:(M.timeVacuum R).value=((∫ p,M.background p ∂R.ρ:ℝ):ℂ) := by
    change (∫ p,(M.background p:ℂ) ∂R.ρ)=_
    rw [integral_complex_ofReal]
  rw [eq,Complex.ofReal_re,Complex.ofReal_im]
  refine ⟨rfl,?_,rfl⟩
  have z:=R.wall.mono (fun p h=>M.background_pos p h)
  refine (integral_pos_iff_support_of_nonneg_ae (z.mono fun _ a=>a.le)
    (M.background_integrable R small)).mpr ?_
  have e:Function.support M.background=ᵐ[R.ρ] (Set.univ:Set M.Path):=by
    filter_upwards [z] with x b
    exact propext (iff_of_true b.ne' (mem_univ x))
  rw [measure_congr e]
  exact R.live

include small in
theorem reference_average {Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (F:M.Path × Ω→Flux) (h:flux_m F) :
    (∫ x:M.Path × Ω,M.realPartition x.1 (F x) 0 ∂R.ρ.prod μ)=(M.timeVacuum R).value.re := by
  rw [integral_prod _ (M.valid_partition R small μ F h 0).1,(M.time_vacuum_value R small).1]
  simp only [M.partition_zero,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,Complex.ofReal_re]

end Model

end UV.OpticalMoment
