import UV.ZeroBoxSlots
import UV.CTOpenGraph

/-! At the two endpoints the signs of the very same measured temporal primitive are opposite. Its removable zero at zero frequency is included in the continuity proof. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open scoped Matrix.Norms.L2Operator SchwartzMap ComplexInnerProductSpace
variable {Z : Type*} [MeasurableSpace Z] [TopologicalSpace Z]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
attribute [local instance] rootedSlotMeasurable rootedSlotBorel
variable {E : Type} {q : Z → E → V}

variable {P K : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [DecidableEq K] {H : RootedHopping ι} {m : ℝ} {r : Z → ℝ}

variable {v a : ℝ} (g : GradedGaugeCutoff v) (hv : 0<v) (ha : 0<a)

include hv in
omit [MeasurableSpace Z] in
theorem measured_cont {ν : Z → ℝ} {p : Z → Spatial} (hn : Continuous ν)
    (hp : Continuous p) (x : ThinCurrentPlane) (z : P →L[ℝ] ℂ) (y : P) :
    Continuous (fun s => g.measuredFunctional a (ν s) (p s) x z y) := by
  have chart : Continuous (fun s => thinSpatialPoint (ν s) (p s)) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => exact hn
    | succ j => exact (PiLp.continuous_apply 2 _ j).comp hp
  have hw : Continuous (fun s => thinPlaneWave (thinSpatialPoint (ν s) (p s)) x) := by
    unfold thinPlaneWave
    fun_prop
  have hd : Continuous (fun s => g.theta (ν s)/ν s) := (divided_cont g hv).comp hn
  simp only [GradedGaugeCutoff.measuredFunctional_apply]
  change Continuous (fun s => Complex.I * (((-Complex.I*(g.theta (ν s)/ν s:ℝ)*
    (Real.exp (-(a*‖p s‖)):ℝ)*z y) * thinPlaneWave (thinSpatialPoint (ν s) (p s)) x).re:ℂ))
  fun_prop

include hv ha in
theorem endpoint_jets (e : CTEnds Z P) (hn : ∀ i,Continuous (e.frequency i))
    (hp : ∀ i,Continuous (e.momentum i)) (us : List P) :
    Regular q (fun z => ctJet us (e.phase g a z) 0) := by
  refine ⟨e.phase_jets g hv ha us,fun z _ => ?_⟩
  have he (y : P) : Continuous (fun s => e.exponent g a s y) := by
    simp only [CTEnds.exponent,ContinuousLinearMap.sum_apply,ContinuousLinearMap.sub_apply]
    exact continuous_finset_sum _ fun i _ =>
      (measured_cont g hv (hn i) (hp i) _ _ _).sub (measured_cont g hv (hn i) (hp i) _ _ _)
  change ContinuousAt (fun s => ctJet us (fun y => Complex.exp (e.exponent g a s y)) 0) z
  simp only [ct_exp_linear,map_zero,Complex.exp_zero,one_mul]
  induction us with
  | nil => exact continuousAt_const
  | cons v us ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (he v).continuousAt.mul ih

end UV.BoxLimit