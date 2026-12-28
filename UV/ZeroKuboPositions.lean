import UV.ZeroKuboQuadrature
import UV.ZeroKuboSampleKernel

/-! Lifting the position cells to the four physical spin coordinates preserves each spatial mass exactly. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open Cells
variable {I : Type} {b : Frame} {ε a : ℝ} (P : Partition b ε I)
    (y : V) (ha : 0<a) (e : ℝ) (A : V → V)
def sites : Labelling SpinPoint (I × Fin 4) where
  site p := (shifted P y p.1,p.2)
  measurable k := by
    simp only [Prod.mk.injEq]
    exact (shifted_meas P y k.1).prod (measurableSet_singleton k.2)

theorem site_mass (i : I × Fin 4) :
    (mesh P).r i ^2 = weight (spinVolume b) (sites P y) i := by
  have he : {x | (sites P y).site x=i} =
      {u | shifted P y u=i.1} ×ˢ ({i.2} : Set (Fin 4)) := by
    ext p
    simp [sites,Prod.ext_iff]
  rw [weight,he,spinVolume,measureReal_prod_prod,shifted_amount]
  simp [mesh,Real.sq_sqrt (amount_nn ..),measureReal_def,amount]

def data (a : ℝ) : Matrix (I × Fin 4) (I × Fin 4) ℂ :=
  Matrix.of fun i j => endpointSpin b a e A (sample P y i.1) (sample P y j.1) (i.2,j.2)
def model (a m : ℝ) := weightedData (data P y e A a) m (mesh P).r

variable [Fintype I]
def step : SlabKernel.Bounded SpinPoint :=
  sampled (sites P y) (data P y e A a) (endpoint_entry_bound b ha).choose_spec.1
    (fun i j => (endpoint_entry_bound b ha).choose_spec.2 e A _ _ i.2 j.2)

theorem step_value (x z : SpinPoint) :
    (step P y ha e A).val x z = endpointSpin b a e A
      (sample P y (shifted P y x.1)) (sample P y (shifted P y z.1)) (x.2,z.2) := rfl

end UV.SlabPhoton.Periodic
