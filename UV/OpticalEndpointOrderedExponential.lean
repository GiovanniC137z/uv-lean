import UV.OpticalEndpointOrderedAbsolute
import UV.OpticalEndpointOrderedConnected

/-! Sum over arbitrary unmarked closed words before the radial average. Substituting the absolute duration integrals and the full independent momentum sum on each cycle still gives a finite bound. -/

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


open SlabOrder Hopping
def positiveLog (p:M.Path) := ∑' n, (∑' k,M.timeMass p n k)/((n:ℝ)+1)
def positiveCycles (p:M.Path) := ∑' m:ℕ,(M.positiveLog p)^m/(m.factorial:ℝ)
theorem cycles_exp (p:M.Path) :
    HasSum (fun m:ℕ=>(M.positiveLog p)^m/(m.factorial:ℝ)) (exp (M.positiveLog p)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp ℝ _

theorem positiveLog_bound (small:2*|M.g|<M.m) :
    ∃ C:ℝ,0≤C ∧ ∀ p:M.Path,M.inside p→
      Summable (fun n=> (∑' k,M.timeMass p n k)/((n:ℝ)+1)) ∧
      M.positiveCycles p≤exp (C*M.B p) := by
  obtain ⟨C,c,b⟩:=M.joint_log_cost small
  refine ⟨C,c,fun p hp=>?_⟩
  obtain ⟨d,h⟩:=b p hp
  have a (n:ℕ):0≤∑' k,M.timeMass p n k:=tsum_nonneg (M.time_mass_nn p n)
  have i (n:ℕ) : (∑' k,M.timeMass p n k)/((n:ℝ)+1)≤∑' k,M.timeMass p n k:=
    div_le_self (a n) (by simp)
  have v:=d.of_nonneg_of_le (fun n=>div_nonneg (a n) (by positivity)) i
  rw [positiveCycles,(M.cycles_exp p).tsum_eq,exp_le_exp]
  exact ⟨v,(v.tsum_le_tsum i d).trans h⟩

theorem signedCycles (p:M.Path) (hp:M.inside p) :
    HasSum (fun m:ℕ=>(M.modesLog p)^m/(m.factorial:ℂ)) (M.background p:ℂ) := by
  rw [←M.modes_partition p hp,Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp ℂ _

def fullAbsolute (R:M.SlabState) (q:M.TimeSample) :=
  ∫⁻ p,M.timeSlots.lengthSum q.d (fun z=>∫⁻ x,∫⁻ y,‖(M.timeSlots.timeBill z:ℂ)*
    M.integrand (fun _=>(M.positiveCycles p:ℂ)) q.F (p,(z,x),y)‖ₑ
      ∂carriers q.n q.ν ∂q.μ) ∂R.ρ

theorem full_absolute (R:M.SlabState) (small:2*|M.g|<M.m) (q:M.TimeSample) :
    M.fullAbsolute R q<⊤ := by
  letI:=M.timeSlots.strings_finite small
  let μ:=(tuples M.timeSlots.strings q.d).prod q.μ
  have h:=M.graph_rule q.incidence
  obtain ⟨P,b⟩:=M.charged_cost h q.pairL q.pairR
  obtain ⟨C,_,w⟩:=M.positiveLog_bound small
  have j:=ENNReal.mul_lt_top (R.paid P C) (measure_lt_top μ univ)
  rw [←lintegral_mul_const' _ _ (measure_ne_top μ univ)] at j
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) j
  filter_upwards [R.wall] with p hp
  let V:=fun _:M.Path × ((Fin q.d→Tape) × q.aux)=>(M.positiveCycles p:ℂ)
  have m:=M.integrand_m (A:=V) measurable_const h.1
  rw [←M.timeSlots.absolute_stretches small (μ:=q.μ) (ν:=carriers q.n q.ν)
    (F:=fun u=>M.integrand V q.F (p,u)) (m.comp (measurable_prodMk_left (x:=p)))]
  refine (lintegral_prod_le _).trans ?_
  rw [←lintegral_const]
  apply lintegral_mono
  intro x
  refine (b V p hp x).trans (mul_le_mul' ?_ le_rfl)
  have u:0≤M.positiveCycles p:=by
    rw [positiveCycles,(M.cycles_exp p).tsum_eq];exact exp_nonneg _
  rw [←ofReal_norm,Complex.norm_real,Real.norm_of_nonneg u]
  exact ENNReal.ofReal_le_ofReal (w p hp).2

end Model

end UV.OpticalMoment
