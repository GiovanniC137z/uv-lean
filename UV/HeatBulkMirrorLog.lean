import UV.HeatBulkMirrorNet
import UV.HeatBulkMirrorSpin

/-! The full real log determinant is invariant under inversion of the position and connection simultaneously. No rotation hypothesis on an interacting state is needed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume
open scoped Classical
namespace Mirror
variable {R:ℝ} (hr:0<R)
open FiniteHop Matrix UV.RelativeSoft.Chord
variable {a m:ℝ} (ha:0<a) (hm:0<m) (e:ℝ) {F G:Connection (frame hr)}
    (v:∀ x,G.A (-x)= -F.A x)

def center (R:ℝ):V:= -WithLp.toLp 2 (top R)
include v ha
theorem reflected {ε:ℝ} {I:Type} (P:Full hr ε I) (m:ℝ):
    model (back P) (center R) e G.A a m= -model P.toPartition 0 e F.A a m:=by
  have b (i:I):Periodic.sample (back P) (center R) i= -Periodic.sample P.toPartition 0 i:=by
    simp only [Periodic.sample,back,mirror,center]
    abel
  have g (i j:I×Fin 4):factor (back P) m i j=factor P.toPartition m i j:=by
    simp only [factor,mesh,mass]
  ext i j:1
  rw [neg_apply,model_entry _ _ _ G,model_entry _ _ _ F,b,b,entry hr ha e v,g,mul_neg]

include hm in
theorem invariant (hb:Spaced (frame hr)):logAt ha e m G=logAt ha e m F:=by
  let ε:=fun n:ℕ=>1/((n:ℝ)+1)
  have hε:Tendsto ε atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  choose s hs using fun n=>cover hr (show 0<ε n by unfold ε;positivity)
  let P:=fun n=>Classical.choice (hs n)
  have t:=recover_log hb ha e m F (fun n=>(P n).toPartition) hε (fun _=>0)
  have u:=recover_log hb ha e m G (fun n=>back (P n)) hε (fun _=>center R)
  refine tendsto_nhds_unique (u.congr ?_) t
  intro n
  rw [reflected hr ha e v]
  exact radial_neg (sized _ _ ha e hm F hb).1

end Mirror
end Volume
end UV.HeatBulk
