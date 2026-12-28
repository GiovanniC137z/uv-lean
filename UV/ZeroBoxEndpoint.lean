import UV.ZeroBoxSource

/-! Open charged rows of the existing common-source action, including opposite endpoint phases, following external unit polarizations. No lower bound on the external charged momentum is used. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open scoped Matrix.Norms.L2Operator SchwartzMap ComplexInnerProductSpace ContDiff
variable {Z : Type*} [MeasurableSpace Z] [TopologicalSpace Z]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
attribute [local instance] rootedSlotMeasurable rootedSlotBorel
variable {E : Type} {q : Z → E → V}

variable {P K : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [DecidableEq K] {H : RootedHopping ι} {m : ℝ} {r : Z → ℝ}

variable [FirstCountableTopology Z] [Nonempty ι] (M : GradedMatterModel ι)
  {v a : ℝ} (g : GradedGaugeCutoff v) (hv : 0<v) (ha : 0<a)
  (U : CTRootedSource Z P K)
  (hS : ∀ i,Continuous (U.shift i))
  (hw : ∀ i j,Continuous (U.weight i j)) (hf : ∀ i j,Flowing (U.vertex i j))

include hv ha hS hw hf in
theorem open_node (e : CTExternal ι Z P K)
    (hn : ∀ i,Continuous (e.ends.frequency i)) (hp : ∀ i,Continuous (e.ends.momentum i))
    (hx : Continuous e.root)
    (hb : ∀ z,(∀ l,point (q z l)≠0) → ContinuousAt (fun s => (e.bra s).val) z)
    (hc : ∀ z,(∀ l,point (q z l)≠0) → ContinuousAt (fun s => (e.ket s).val) z) :
    Regular q ((U.action M.rooted).openCoefficient (M:=M) g a e) := by
  apply elementary_row g hv ha ((U.action M.rooted).fullShift (M:=M))
    M.mass_pos measurable_const continuous_const hS e hn hp hx
  · exact fun u vs i j _ _ =>
      (source_contact U M.rooted (m:=M.mass) hw hf hx e.measurable u vs i j).continuousAt
  · exact ⟨⟨e.left,1,fun z => (e.bra z).property.le⟩,hb⟩
  exact ⟨⟨e.right,1,fun z => (e.ket z).property.le⟩,hc⟩

end UV.BoxLimit