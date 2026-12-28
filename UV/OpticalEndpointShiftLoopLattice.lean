import UV.OpticalEndpointShiftLoopSite
import UV.OpticalEndpointShiftLoopTrace
import UV.OpticalEndpointShiftExponential

/-! The same absolutely convergent onsite-relative determinant as in the reflection proof, reconstructed from all loop lengths and all spatial sites before averaging the lifted angle. -/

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

theorem log_lattice (hb:M.E.b=0) (small:2*|M.g|<M.m) (l:ℤ) (q:M.History) (hp:M.inside q.1) :
    HasSum (fun k=>M.cycleLog (M.field q.1 (M.shift l q) k))
      (∫ z,M.loopTrace l q z ∂M.cycles) := by
  have i:=M.loopTrace_i hb small l q hp
  rw [M.sites_resolved small] at i ⊢
  apply (hasSum_integral_measure i).congr_fun
  intro k
  exact (M.site_log (V:=M.field q.1 (M.shift l q) k)
    (M.drive_c _ _ (M.shift_c _ _)) (M.scalar_price hb _ _ (M.shift_unit _ _)) small
    (i.mono_measure (Measure.le_sum _ k)) (fun _ _ _=>rfl)).symm

theorem exp_lattice (hb:M.E.b=0) (small:2*|M.g|<M.m) (l:ℤ) (q:M.History) (hp:M.inside q.1) :
    M.stock l 1 q=Complex.exp (∫ z,M.loopTrace l q z ∂M.cycles) := by
  have u:=M.log_lattice hb small l q hp
  have e (k:Site) : M.factor q.1 (M.shift l q) k=Complex.exp (M.cycleLog (M.field q.1 (M.shift l q) k)) :=
    Flow.exact_exponential M.hm M.ht (M.drive_c _ _ (M.shift_c _ _))
  rw [stock,relative,if_pos hp,determinant,pow_one]
  simp_rw [e,Complex.exp_eq_exp_ℂ]
  exact (u.exp (𝕂:=ℂ)).tprod_eq

theorem stock_loops (hb:M.E.b=0) (small:2*|M.g|<M.m) (l:ℤ) (q:M.History) (hp:M.inside q.1) :
    HasSum (fun n=>∫ z:Rings n,(∏ i,M.loopTrace l q (z i))/(n.factorial:ℂ) ∂M.ringLaw n)
      (M.stock l 1 q) := by
  letI:=M.cycles_sigma small
  rw [M.exp_lattice hb small l q hp,Complex.exp_eq_exp_ℂ]
  apply (NormedSpace.expSeries_div_hasSum_exp ℂ _).congr_fun
  intro n
  rw [integral_div,ringLaw,integral_fintype_prod_eq_pow,Fintype.card_fin]

end Model

end UV.OpticalMoment
