import UV.ZeroBoxWilsonJet

/-! The directional derivative passes through the full fraction integral. Bounds are uniform in the base shift and all incident photons. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open scoped SchwartzMap Matrix.Norms.L2Operator
variable {Q ι : Type*} [MeasurableSpace Q] [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
attribute [local instance] rootedSlotMeasurable rootedSlotBorel

theorem along_wilson (w : RootWilsonRoute Q) (f : 𝓢(Spatial,Mat))
    (s : Q) (v : UnitVector Spatial) (x : Spatial) (t : ℝ) :
    HasDerivAt (fun b : ℝ => w.value f s (x+b • v.val))
      ((more w v).value f s (x+t • v.val)) t := by
  let μ := twoBandPathFractions w.order
  let y := fun z : Fin w.order → ℝ => w.base s+∑ j,z j • w.photon j s
  have hy : Continuous y := by unfold y; fun_prop
  let dirs : Fin (w.order+1) → UnitVector Spatial := Fin.cons v w.direction
  let F := fun b : ℝ => fun z => jet f w.direction (x+b • v.val+y z)
  let D := fun b : ℝ => fun z => jet f dirs (x+b • v.val+y z)
  have hm b : Continuous (F b) := (jet_cont _ _).comp (continuous_const.add hy)
  have hd b : Continuous (D b) := (jet_cont _ _).comp (continuous_const.add hy)
  have hi : Integrable (F t) μ :=
    (integrable_const (SchwartzMap.seminorm ℝ 0 w.order f)).mono'
      (hm t).aestronglyMeasurable (ae_of_all _ fun _ => jet_bound _ _ _)
  have hw (z) (b) : HasDerivAt (fun a => F a z) (D b z) b := by
    simpa only [F,D,dirs,add_right_comm x (y z)] using jet_step f w.direction v (x+y z) b
  rw [more_eq]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D) (μ:=μ)
    (x₀:=t) (bound:=fun _ => SchwartzMap.seminorm ℝ 0 (w.order+1) f) zero_lt_one
    (.of_forall fun b => (hm b).aestronglyMeasurable) hi (hd t).aestronglyMeasurable
    (ae_of_all _ fun _ _ _ => jet_bound _ _ _) (integrable_const _)
    (ae_of_all _ fun z b _ => hw z b)).2

def advance (v : UnitVector Spatial) (w : RootCarrierRoute Q) : RootCarrierRoute Q :=
  { w with directions := (0,v.val) :: w.directions }

theorem along_carrier (H : RootedHopping ι) {m : ℝ} (hm : 0<m) (w : RootCarrierRoute Q)
    (r : ℝ) (s : Q) (v : UnitVector Spatial) (x : RootMomentum) (t : ℝ) :
    HasDerivAt (fun b : ℝ => w.value H m r s (x+b • ((0,v.val) : RootMomentum)))
      ((advance v w).value H m r s (x+t • ((0,v.val) : RootMomentum))) t := by
  simpa only [RootCarrierRoute.value,H.actual_jet hm,advance,RootedInverseWord.jet,
    add_right_comm x (w.shift s)] using
    (RootedInverseWord.jet H w.directions).derivative H hm r (x+w.shift s) (0,v.val) t

end UV.BoxLimit