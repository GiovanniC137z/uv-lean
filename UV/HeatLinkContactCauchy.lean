import UV.HeatLinkContactBook
import Mathlib.Analysis.Complex.CauchyIntegral

/-! The cost of one complex derivative on half of a norm ball, proved by testing unit vectors on scalar circles. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Contact

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop Periodic
open UV.HeatBulk.Variation UV.WilsonCharge
open scoped ComplexInnerProductSpace
variable {b : Frame} {r P Q : Connection b → ℝ} {n : ℕ}
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

theorem half_ball {g : E → G} (hg : Differentiable ℂ g)
    {A P : ℝ} (hA : 0 < A) {x : E} (h : ∀ y, ‖y-x‖ ≤ A → ‖g y‖ ≤ P)
    (y : E) (hy : ‖y-x‖ ≤ A/2) : ‖fderiv ℂ g y‖ ≤ P/(A/2) := by
  have p : 0 ≤ P := (norm_nonneg _).trans (h x (by simpa using hA.le))
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let L (z : ℂ) := y + z • v
  have d (z : ℂ) : HasDerivAt L v z := by
    simpa only [L,one_smul] using (((hasDerivAt_id' z).smul_const v).const_add y)
  have hd := (hg y).hasFDerivAt
  have l : HasDerivAt (g ∘ L) (fderiv ℂ g y v) 0 := by
    have d0 : HasFDerivAt g (fderiv ℂ g y) (L 0) := by simpa [L] using hd
    exact d0.comp_hasDerivAt 0 (d 0)
  rw [← l.deriv]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
    (hg.comp (f:=L) (fun z => (d z).differentiableAt)).diffContOnCl
  intro z hz
  apply h
  have u : ‖z‖ = A/2 := by simpa [Metric.mem_sphere,dist_zero_right] using hz
  change ‖y+z • v-x‖ ≤ A
  rw [add_sub_right_comm]
  apply (norm_add_le ..).trans
  rw [norm_smul,hv,u]
  linarith

theorem cascade {g : E → G} (hg : Differentiable ℂ g)
    {u : Connection b → E} {B : Connection b} (a : Along u B) :
    diff (g ∘ u) B = (fun x => fderiv ℂ g (u x) (diff u B x)) ∧ Along (g ∘ u) B := by
  apply identifies
  intro x t
  exact ((hg (u (shift x B t))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (a x t)


end UV.SlabPhoton.Contact
