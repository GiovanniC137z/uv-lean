import UV.OpticalEndpointModel
import UV.CTContinuumSew

/-! Project incidence routings onto the spatial coordinates of the selected plane. Auxiliary scalar coordinates are kept separate from the physical photon frequencies. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace ContinuousLoop

def pack (t : ℝ) (p : Spatial) := orderedPhotonChart.symm (t,p)
def space (q : OSFourSpace) := (orderedPhotonChart q).2

theorem time_pack (t : ℝ) (p : Spatial) : pack t p 0=t := by
  change (orderedPhotonChart (pack t p)).1=t
  simp [pack]

theorem space_pack (t : ℝ) (p : Spatial) : space (pack t p)=p := by
  simp [space,pack]

theorem pack_succ (t : ℝ) (p : Spatial) (i : Fin 3) : pack t p i.succ=p i := by
  rw [←ordered_photon_chart_space (pack t p) i]
  exact congrFun (congrArg (fun q:Spatial=>fun j=>q j) (space_pack t p)) i

theorem space_zero : space 0=0 := by
  ext i;rw [space,ordered_photon_chart_space];rfl

def box (J : Type) : ((J→ℝ) × (J→Spatial)) ≃ₗ[ℝ] (J→OSFourSpace) where
  toFun z i:=pack (z.1 i) (z.2 i)
  invFun z:=(fun i=>z i 0,fun i=>space (z i))
  left_inv z:=by ext <;> simp [time_pack,space_pack]
  right_inv z:=by
    funext i
    exact orderedPhotonChart.symm_apply_apply _
  map_add' a b:=by
    ext i j
    cases j using Fin.cases <;> simp [time_pack,pack_succ]
  map_smul' a b:=by
    ext i j
    cases j using Fin.cases <;> simp [time_pack,pack_succ]

open MeasureTheory.Measure

theorem pull {X Y F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] [MeasureSpace Y]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [BorelSpace Y]
    [IsAddHaarMeasure (volume : Measure Y)] [NormedAddCommGroup F]
    (U : X ≃ₗ[ℝ] Y) (μ : Measure X) [IsAddHaarMeasure μ] {f : Y→F} (hf : Integrable f) :
    Integrable (fun x=>f (U x)) μ := by
  let V:=U.toContinuousLinearEquiv
  haveI : IsAddHaarMeasure (μ.map V) := V.isAddHaarMeasure_map μ
  have he:=isAddLeftInvariant_eq_smul (μ.map V) (volume : Measure Y)
  have hj : Integrable f (μ.map V) := by
    rw [he]
    exact hf.smul_measure ENNReal.coe_ne_top
  exact (integrable_map_measure hj.aestronglyMeasurable V.continuous.aemeasurable).mp hj

end ContinuousLoop

end UV.OpticalMoment
