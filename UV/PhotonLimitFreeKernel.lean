import UV.PhotonLimitDensity

/-! The continuum Maxwell form on translated, projected, spatially smoothed evaluations. Time is exact and remains unsmeared. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell


open Mesh
abbrev Probe:=ℝ×Spatial×Spatial

def sample (S:Cell) (z:Probe):=S.sensor z.2.1 z.2.2 z.1
def elem (z w:Probe) (q:Spatial):=
  Mesh.amplitude (z.2.1-w.2.1) q*core q z.2.2 w.2.2 (z.1-w.1)
def continuum (z w:Probe):=∫ q,elem z w q

theorem elem_le (z w:Probe) (q:Spatial):‖elem z w q‖≤fuel q*(‖z.2.2‖*‖w.2.2‖):=by
  rw [elem,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (Mesh.amplitude_g ..) (core_abs ..) (abs_nonneg _) (fuel_nn _)

theorem elem_zero (z w:Probe):elem z w 0=0:=by simp [elem,Mesh.amplitude]

theorem elem_m (z w:Probe):Measurable (elem z w):=by
  unfold elem Mesh.amplitude core
  simp_rw [trans_formula]
  have :=fuel_m
  fun_prop

theorem elem_ct (q:Spatial) (z w:Probe) (a:q≠0):
    ContinuousAt (fun x:Spatial×Probe×Probe=>elem x.2.1 x.2.2 x.1) (q,z,w):=by
  unfold elem Mesh.amplitude core
  simp_rw [trans_formula]
  unfold fuel smooth
  fun_prop (disch:=simp only [ne_eq];positivity)

theorem elem_int (z w:Probe):Integrable (elem z w):=
  (fuel_int.mul_const _).mono' (elem_m z w).aestronglyMeasurable (ae_of_all _ (elem_le z w))


end Cell
end UV.PhotonLimit
