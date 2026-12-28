import UV.ZeroBoxDerivedMeasure
import UV.ZeroBoxFourier

/-! Evaluate the physical spatial Fourier normalization directly on
the source jet, after integrating all mark fractions. For each sampled
charged mode the lifts can be taken before the joint trace, while the
geometric-time momentum always remains continuous. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open UV.CommonSink
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L]
  (H : RootedHopping ι) {m : ℝ} (u : Kind L) {us : List L} (q : L → V)

theorem density_grid {d : ℝ} (hd : 0<d) (hq : ∀ i,Grid d (point (q i)))
    (hn : us.Nodup) (j : Mode) (t : ℝ) :
    density H m u us q (t,node d j)=∫ r : ℝ,
      (collect (fun l => bill u (clamp r).val l •
        (∑' w,windingTerm H m u (clamp r) q (t,node d j) d l w))
        (.mixed us)).trace ∂segment := by
  have hj : Grid d (node d j) := fun i => ⟨j i,rfl⟩
  exact integral_congr_ae (.of_forall fun r => radiate_grid H m u q (t,node d j) hd hq hj hn _)

variable [Nonempty ι] (hm : 0<m)
include hm

theorem normalized_box {R : ℝ} (hR : 1≤R) (hn : us.Nodup) :
    ((2*Real.pi)⁻¹ ^ 3 : ℝ) • boxIntegral (reciprocal R) (density H m u us q) =
      ((2*Real.pi*R)⁻¹ ^ 3 : ℝ) •
      (∑' j : Mode,∫ t : ℝ,density H m u us q (t,node (reciprocal R) j)) := by
  obtain ⟨hd,hs⟩ := reciprocal_positive hR
  let d := reciprocal R
  let f : RootMomentum → RootMomentum := fun y => (y.1,floorAt d y.2+0)
  have hf : Measurable f := measurable_fst.prodMk
    (((floor_meas d).comp measurable_snd).add measurable_const)
  have hi := (measured_loop H u q hm hn f hf (fun _ _ h => h.grid d hd hs 0)).1
  have hg : Integrable (fun y => freq (density H m u us q) (floorAt d y+0)) :=
    hi.integral_prod_right
  simp only [add_zero] at hg
  have he : boxIntegral d (density H m u us q) =
      d^3 • (∑' j : Mode,∫ t : ℝ,density H m u us q (t,node d j)) := by
    simp only [boxIntegral,sumAt,add_zero]
    exact floor_sum hd _ hg
  rw [he,smul_smul,reciprocal_volume]

theorem normalized_space (hn : us.Nodup) :
    ((2*Real.pi)⁻¹ ^ 3 : ℝ) • (∫ x,density H m u us q x)=
      ((2*Real.pi)⁻¹ ^ 3 : ℝ) • (∫ p,∫ t : ℝ,density H m u us q (t,p)) :=
  congrArg (fun z : ℂ => ((2*Real.pi)⁻¹ ^ 3 : ℝ) • z)
    (integral_prod_symm _ (measured_loop H u q hm hn id measurable_id
      (fun _ _ h => ⟨h.joint,h.total⟩)).1)

end UV.BoxLimit.Source
