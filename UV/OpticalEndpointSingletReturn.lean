import UV.OpticalEndpointSingletEnds
import UV.OpticalEndpointBulkOrders

/-! A literal four-end vertex returning twice to the same time. The two momenta are independent and all four normalizations cancel before the integrals. -/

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
open CircleClock RadialCut
attribute [local instance] RadialCut.lawProb radial_stationary

open UV.FixedShell (Coeff)
open UV.FixedShell.Coeff

variable {μ : ℝ} (h : 0<μ)

def pairsAtOne := List.ofFn (id : Fin 2→Fin 2)
theorem both : exactList pairsAtOne := List.Perm.refl _

def doubleLoop : M.constitutive.Shifting where
  n:=2
  aux:=Unit
  fractions:=Measure.dirac ()
  carrier:=ℝ
  ν:=M.constitutive.slab
  F:=fun q=>M.constitutive.quartic h pairsAtOne pairsAtOne (q.1,q.2,0)
  l:=pairsAtOne
  r:=pairsAtOne
  incidence:=M.constitutive.quartic_graph h M.calibrated_powers.1 _ _
    (by simp [pairsAtOne])
  pairL:=both
  pairR:=both

theorem double_value (q : M.constitutive.Base (Aug Unit) 2 × ℝ) (t : q.2∈Icc 0 M.T) :
    (M.doubleLoop h).F q=
      M.constitutive.scalarList μ false pairsAtOne q.1.1 q.2 q.1.2.2 *
      M.constitutive.scalarList μ true pairsAtOne q.1.1 q.2 q.1.2.2 :=
  M.constitutive.bare_quartic h pairsAtOne pairsAtOne (q.1,q.2,0) t

theorem literal_return (l : ℤ) (N : ℕ) (d : Preparation) :
    ((M.doubleLoop h).actual (fun _=>false) l N d).good :=
  (M.doubleLoop h).actual_absolute _ _ _ _

theorem mixed_calibration : M.constitutive.E.α/2=M.constitutive.E.γ := by
  rw [M.calibrated_powers.2.2.1,M.calibrated_powers.2.2.2]
  ring

end Model

end UV.OpticalMoment
