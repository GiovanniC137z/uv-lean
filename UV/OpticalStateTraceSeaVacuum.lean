import UV.OpticalStateTracePath
import UV.RelativisticFlightSeaResult

/-! The reference factor and the full dispersive sea determinant are retained in the comparison of vacuum terms. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.OpticalMoment.StateTrace

set_option maxHeartbeats 1500000

open UV.WilsonForm.AngularVacuum UV.ThermalPair.Duhamel UV.OpticalMoment.Model
open scoped ComplexInnerProductSpace

open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.MovingChargedDepth
open Product CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open UV.FixedShell (Coeff)
open UV.FixedShell.Coeff

open UV.SectorPlane UV.NeutralTipPair

open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.Flight
open Hopping Hopping.Window Gap Magnetic AllStrength SlabKernel
open UV.FixedShell

variable (M : Model) {d : ℕ} (D : PairSpecies d) {p q : Preparation}
  {ρ : State →L[ℂ] State}

def seaEnds : Ends M.geometry (M.seaForm D) where
  left := M.endAt 0
  right := M.endAt M.T
  left_q := at_end M _
  right_q := at_end M _
  factor z := (M.hold z.1:ℂ) * M.seaVac D z
  eq v w z := by
    rw [seaForm,seaAmp,entrance_value,mul_assoc (conj _)]
  int := M.sea_integrable D

theorem sea_shared (rp : Represents p.v ρ) (rq : Represents q.v ρ) :
    Common M.geometry (M.seaForm D) p q ∧
      (M.commonTerm D p).value = (M.commonTerm D q).value := by
  obtain ⟨C,_,b⟩ := M.roof_bound (M.T*M.seaRate D)
  have f (v w : State) : (∫ z, ‖M.seaForm D v w z‖ ∂M.geometry) ≤ ‖v‖ * (C * ‖w‖) :=
    (integral_mono_ae (M.sea_integrable D v w).norm (b v w).1
      (M.good_geo.mono fun z h => M.sea_roof D v w z h)).trans (b v w).2
  have A := seaEnds M D
  have u := M.polar_good D p
  have v := M.polar_good D q
  refine ⟨A.common f rp rq u v,?_⟩
  rw [commonTerm,commonTerm,Term.value_scale,Term.value_scale]
  exact congrArg (_ * ·) (A.independent f p q rp rq u v)

end UV.OpticalMoment.StateTrace
