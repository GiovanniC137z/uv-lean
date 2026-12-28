import UV.ZeroBoxWilsonJet
import UV.ZeroBoxPhoton
import UV.ZeroBoxCut
import UV.CTOpenBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Open-line factors at ordinary momenta. All spatial covariances retain their Wilson chord average and the external hopping shifts can vary without a uniform momentum bound. -/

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
variable {E : Type} (q : Z → E → V)

def Regular {D : Type*} [NormedAddCommGroup D] [MeasurableSpace D] (f : Z → D) :=
  CTBound f ∧ ∀ z,(∀ i,point (q z i)≠0) → ContinuousAt f z

theorem open_hop [FirstCountableTopology Z] (H : RootedHopping ι)
    (w : RootWilsonRoute Z) (hb : Continuous w.base) (hw : ∀ i,Continuous (w.photon i))
    {x : Z → RootMomentum} (hc : Continuous x) :
    Continuous (fun z => w.value H.symbol z (x z).2) := by
  let A := SchwartzMap.seminorm ℝ 0 w.order H.symbol
  apply continuous_iff_continuousAt.mpr
  intro z
  let F := fun y : Z => fun t : Fin w.order → ℝ => jet H.symbol w.direction
    ((x y).2+(w.base y+∑ i,t i • w.photon i y))
  have h₁ (y : Z) : Continuous (F y) := by
    apply (jet_cont H.symbol w.direction).comp
    fun_prop
  have h₂ (t : Fin w.order → ℝ) : Continuous (fun y => F y t) :=
    (jet_cont H.symbol w.direction).comp
      (hc.snd.add (hb.add (continuous_finset_sum _ fun i _ => continuous_const.smul (hw i))))
  exact tendsto_integral_filter_of_dominated_convergence (F:=F) (f:=F z)
    (μ:=twoBandPathFractions w.order) (l:=𝓝 z) (fun _ => A)
    (.of_forall fun y => (h₁ y).aestronglyMeasurable)
    (.of_forall fun _ => ae_of_all _ fun _ => jet_bound _ _ _) (integrable_const _)
    (ae_of_all _ fun t => (h₂ t).tendsto z)

end UV.BoxLimit