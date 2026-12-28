import UV.OpticalEndpointCircleCoordinates

/-! Endpoint estimate and positive square-root preparations directly in the untransformed physical L² space. -/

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

theorem weighted_graph (q : M.Shifting) (l : ℤ) (N : ℕ) :
    ∃ D : ℝ,0≤D ∧ ∀ v w : NormalVector,
      Integrable (M.insertion l N q.F (toStationary v) (toStationary w)) (M.polarLaw q.n q.fractions q.ν) ∧
      (∫ z,‖M.insertion l N q.F (toStationary v) (toStationary w) z‖ ∂M.polarLaw q.n q.fractions q.ν)
        ≤‖v‖*(D*‖w‖) := by
  obtain ⟨D,d,b⟩:=q.uniform l N
  refine ⟨D,d,fun v w=>?_⟩
  simpa only [normal_norm] using b (toStationary v) (toStationary w)

def physicalPreparation (b : HilbertBasis ℕ ℂ NormalVector) (S : NormalVector →L[ℂ] NormalVector)
    (h : S≠0) (hs : Summable (fun i=>‖S (b i)‖^2)) : Preparation where
  v i:=toStationary (S (b i))
  trace:=by simpa only [normal_norm] using hs
  nz:=by
    by_contra! hz
    apply h
    apply ContinuousLinearMap.ext
    intro x
    have zero (i : ℕ) : S (b i)=0 := by
      rw [←norm_eq_zero,←normal_norm,hz i,norm_zero]
    have e := (b.hasSum_repr x).mapL S
    have z : HasSum (fun _ : ℕ=>(0:NormalVector)) (S x) := by
      simpa only [map_smul,zero,smul_zero] using e
    exact z.unique hasSum_zero

end Model

end UV.OpticalMoment
