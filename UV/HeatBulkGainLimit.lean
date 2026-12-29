import UV.HeatBulkWirePhase

/-! Both signed transfers converge even when the tested direction follows the varying momentum. Transversality is only needed for the sign. -/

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

variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ)
open Soft
open scoped Classical
variable (k:MeanZeroMode) (u:ConeUnitDirection)

open Lattice

include hm ha in
theorem gain_limit {r:ℕ→ℝ} (h:Tendsto r atTop atTop)
    {v:ℕ→ConeUnitDirection} (hu:Tendsto v atTop (𝓝 u))
    {q:ℕ→V} {p:V} (hp:Tendsto q atTop (𝓝 p)) (z:p≠0):
    Tendsto (fun n=>gain m a (r n) (v n) (q n)) atTop
      (𝓝 (1/2*response m a u p+1/2*response m a u (-p))):=by
  have hw:Tendsto (fun n=>weight a (q n)) atTop (𝓝 (weight a p)):=by
    unfold weight
    exact (( (hp.norm.const_mul (-a)).rexp.pow 2).mul
      ((hp.norm.inv₀ (norm_ne_zero_iff.mpr z)).pow 2)).const_mul _
  have b:=hw.mul (((fromGrid_limit hm ha h hu hp).const_mul (1/2:ℝ)).add
    ((fromGrid_limit hm ha h hu hp.neg).const_mul (1/2:ℝ)))
  unfold response
  rw [show weight a (-p)=weight a p by simp [weight]]
  convert b using 2
  ring

def descent (m a r c:ℝ):Prop:=
  ∀ (w:ConeUnitDirection) (p:V),p≠0 → ‖p‖<r → ⟪p,(lockedUnit w).val⟫=0 →
    response m a w p< -2*c

include hm ha in
theorem gain_eventually {t:ℕ→ℝ} (h:Tendsto t atTop atTop)
    {v:ℕ→ConeUnitDirection} (hu:Tendsto v atTop (𝓝 u))
    {q:ℕ→V} {p:V} (hp:Tendsto q atTop (𝓝 p)) (z:p≠0)
    {r c:ℝ} (hd:descent m a r c) (b:‖p‖<r) (j:⟪p,(lockedUnit u).val⟫=0):
    ∀ᶠ n in atTop,gain m a (t n) (v n) (q n)< -2*c:=by
  have pos:=hd u p z b j
  have neg:=hd u (-p) (neg_ne_zero.mpr z) (by simpa using b) (by rw [inner_neg_left,j,neg_zero])
  exact (gain_limit ha hm u h hu hp z).eventually (gt_mem_nhds (by linarith))

end Volume
end UV.HeatBulk
