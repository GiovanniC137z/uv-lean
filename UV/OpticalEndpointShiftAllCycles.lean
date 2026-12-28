import UV.OpticalEndpointShiftMany

/-! Sum the joint absolute integral over all possible numbers of additional closed lines. The exponential cost is independent of the external shift, marks and seam variables. -/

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


open Product.Ports

abbrev Extra (d b:ℕ) := Rings b × Plane (d+b)
abbrev extraLaw (d b:ℕ) := (M.ringLaw b).prod (volume:Measure (Plane (d+b)))
theorem extra_sf (small:2*|M.g|<M.m) (d b:ℕ) : SFinite (M.extraLaw d b) := by
  letI:=M.rings_sf small b
  exact Measure.prod.instSFinite

theorem all_cycles (hb:M.E.b=0) (small:2*|M.g|<M.m) :
    ∃ C:ℝ,0≤C ∧ ∀ (D:BundleGap) (k:D.Sector) (p:M.Path),M.inside p→
      ∀ {d:ℕ} (P:Ports d),P.valid→∀ (f:∀ n,Extra d n→Moves), (∀ n,Measurable (f n)) →
      ∀ c:ℂ,(∑' n,∫⁻ q,‖c*M.closedCycles D k p P (f n) q.1 q.2‖ₑ ∂M.extraLaw d n)≤
        ‖c‖ₑ*ENNReal.ofReal (P.cost M.T)*ENNReal.ofReal (exp (C*M.B p)) := by
  obtain ⟨C,c,b⟩:=M.ring_sum small
  refine ⟨C,c,fun D k p hp d P h f a v=>?_⟩
  refine le_trans ?_ (mul_le_mul' le_rfl (b p hp))
  rw [←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  refine (lintegral_prod_le _).trans ?_
  rw [←lintegral_const_mul' _ _ (ENNReal.mul_ne_top enorm_ne_top ENNReal.ofReal_ne_top)]
  apply lintegral_mono
  intro z
  simp only [enorm_mul]
  rw [lintegral_const_mul' _ _ enorm_ne_top,mul_assoc]
  exact mul_le_mul' le_rfl (M.cycles_sewn D k hb p P h (a n) z).2.2

end Model

end UV.OpticalMoment
