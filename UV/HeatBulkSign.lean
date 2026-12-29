import UV.HeatBulkAxes
import UV.HeatBulkTransfer

/-! Uniform transverse sign for the continuum symbol with the physical heat multiplier and Fourier normalization. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks UV.RelativeSoft
open UV.FurtherCurvatureShell UV.ThermalTrace UV.MarkedRay
open scoped Matrix.Norms.L2Operator ContDiff Classical
namespace Soft
local notation "V" => OSFourSpace
variable {m a:ℝ} (hm:0<m) (ha:0<a)
open Volume.Lattice UV.OpticalMoment.Model.Tower

def response (m a:ℝ) (u:ConeUnitDirection) (p:V):=
  weight a p * ∫ k,thermalResponse m a u p k

include hm ha in
theorem negative :
    ∃ r c:ℝ,0<r ∧ 0<c ∧ ∀ (u:ConeUnitDirection) (p:V),
      p≠0 → ‖p‖<r → ⟪p,(lockedUnit u).val⟫=0 → response m a u p< -2*c:=by
  let y:=heatTransverseSoftCoefficient m a
  have hd:Tendsto (fun t:ℝ=>Real.exp (-a*t)^2) (𝓝[≠] 0) (𝓝 1):=by
    simpa using (show Continuous (fun t:ℝ=>Real.exp (-a*t)^2) by fun_prop).continuousWithinAt
      (x:=0) (s:={0}ᶜ) |>.tendsto
  obtain ⟨b,h⟩:=heat_width_divided_limit hm ha hd
  obtain ⟨r,d,s⟩:=Metric.mem_nhdsWithin_iff.mp
    (b.eventually (lt_mem_nhds (show 2*(y/4)<heatTransverseSoftCoefficient m a by dsimp [y];linarith)))
  refine ⟨r,y/4,d,by dsimp [y];positivity,?_⟩
  intro u p hp lt t
  have z:=s (a:=‖p‖) ⟨by simpa [Metric.mem_ball] using lt,by simp [hp]⟩
  unfold response
  rw [reduction hm ha u t,weight,coeff]
  simp only [mem_setOf_eq] at z
  convert neg_lt_neg z using 1 <;> ring

include hm ha in
theorem all_bound {B:ℝ} (hB:0≤B):
    ∃ C:ℝ,0≤C ∧ ∀ u p k, ‖p‖≤B → ‖thermalResponse m a u p k‖≤C*shell k:=by
  obtain ⟨C,g,h⟩:=response_pair_bound hm ha softTransverse hB
  refine ⟨C,g,?_⟩
  intro u p k hp
  let L:Motion:=(ℝ ∙ ((lockedUnit u).val-(lockedUnit softTransverse).val))ᗮ.reflection
  have s:L (lockedUnit u).val=(lockedUnit softTransverse).val:=
    Submodule.reflection_sub (by rw [(lockedUnit u).property,(lockedUnit softTransverse).property])
  rw [←rotated hm s.symm]
  refine (Complex.abs_re_le_norm _).trans ((norm_sub_le ..).trans ?_)
  simpa only [normalPacketWeight,L.norm_map,shell,one_div] using h (L p) (L k) (by simpa using hp)

end Soft
end UV.HeatBulk
