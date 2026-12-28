import UV.OpticalEndpointCirclePreparation

/-! The same angular transfer normalizes every order. Its countably prepared vacuum term is absolutely integrable, real and strictly positive. -/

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
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary

open UV.FixedShell

variable (l : ℤ) (N : ℕ) (d : Preparation)

def angularVacuum : Term where
  base:=ℕ × M.History
  μ:=Measure.count.prod M.geometry
  val:=d.folded (M.kernelAt l N)

theorem vacuum_trace : (M.angularVacuum l N d).good :=
  d.trace_bound (M.kernelAt_m l N) (M.denominator_bound l N)

def diagonalValue (i : ℕ) := ∫ q,M.kernelAt l N (d.v i) (d.v i) q ∂M.geometry

theorem vacuum_series :
    HasSum (M.diagonalValue l N d) (M.angularVacuum l N d).value := by
  have i : Integrable (d.folded (M.kernelAt l N)) (Measure.count.prod M.geometry) :=
    M.vacuum_trace l N d
  have h : Integrable (M.diagonalValue l N d) Measure.count:=i.integral_prod_left
  have s:= (integrable_count_iff.mp h).of_norm.hasSum
  have e : (M.angularVacuum l N d).value=∑' k,M.diagonalValue l N d k := by
    change (∫ q,d.folded (M.kernelAt l N) q ∂Measure.count.prod M.geometry)=_
    rw [integral_prod _ i,integral_countable' i.integral_prod_left]
    simp only [count_real_singleton,one_smul,diagonalValue,Preparation.folded]
  rwa [e]

theorem vacuum_positive :
    0<(M.angularVacuum l N d).value.re ∧ (M.angularVacuum l N d).value.im=0 := by
  obtain ⟨i,h⟩:=d.nz
  have s:=M.vacuum_series l N d
  have r:=Complex.hasSum_re s
  have z:=Complex.hasSum_im s
  refine ⟨?_,z.unique ?_⟩
  · rw [←r.tsum_eq]
    exact r.summable.tsum_pos (fun k=>(M.denominator_real l N (d.v k)).1) i
      (M.denominator_strict l N h)
  · have e : (fun k=>(M.diagonalValue l N d k).im)=(fun _=>0) :=
      funext fun k=>(M.denominator_real l N (d.v k)).2
    rw [e]
    exact hasSum_zero

theorem vacuum_nonzero : (M.angularVacuum l N d).value≠0 := by
  intro h
  have p:=(M.vacuum_positive l N d).1
  rw [h,Complex.zero_re] at p
  exact lt_irrefl _ p

end Model

end UV.OpticalMoment
