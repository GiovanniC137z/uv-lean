import UV.RelativisticFlightTowerOnto

/-! The bounded self-adjoint inverse acts on the whole double Hilbert space. Its image is exactly the unbounded graph domain. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
open Product
namespace Model
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Hop
variable (D:Hop) (M:Model) (x:S)

def inverse (M:Model) (x:S):D.Space→L[ℂ]D.Space:=
  let A:D.Space→ₗ[ℂ]D.Space:=
    { toFun:=fun f=>(D.solve M x f).choose
      map_add':=fun u v=>D.unique_input M x (D.solve M x (u+v)).choose_spec.1
        (D.mapped M x (D.solve M x u).choose_spec.1 (D.solve M x v).choose_spec.1)
      map_smul':=fun c u=>D.unique_input M x (D.solve M x (c • u)).choose_spec.1
        (D.scale M x (D.solve M x u).choose_spec.1 c) }
  A.mkContinuous (limit M x)⁻¹ fun f=>(D.solve M x f).choose_spec.2

theorem applied (f:D.Space):D.domain M x (D.inverse M x f) f:=(D.solve M x f).choose_spec.1
theorem inv_bound (f:D.Space):‖D.inverse M x f‖≤(limit M x)⁻¹*‖f‖:=(D.solve M x f).choose_spec.2
theorem inv_equiv {u f:D.Space}:D.domain M x u f ↔ D.inverse M x f=u:=by
  exact ⟨D.unique_input M x (D.applied M x f),fun h=>h ▸ D.applied M x f⟩
theorem inv_faithful:Function.Injective (D.inverse M x):=by
  intro u v h
  exact D.unique_value M x (D.applied M x u) ((D.inv_equiv M x).mpr h.symm)
theorem inv_symmetric:(D.inverse M x).toLinearMap.IsSymmetric:=by
  intro u v
  exact (D.symmetry M x (D.applied M x u) (D.applied M x v)).symm

theorem shift (i:Label):
    (D.signed M x i:ℂ) • D.inverse M x (D.onsite i)=
      D.onsite i-D.inverse M x (D.mix x (D.onsite i)):=by
  have h:=(D.inv_equiv M x).mp (D.value_domain M x i)
  rwa [value,map_add,map_smul,←eq_sub_iff_add_eq] at h

end Hop
end Tower
end Model
end UV.OpticalMoment
