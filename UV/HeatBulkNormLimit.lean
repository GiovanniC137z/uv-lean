import UV.HeatBulkOscillation

/-! The divided response converges in operator norm, simultaneously on the full Hilbert space. The fourth-order estimate follows without interchanging an operator derivative with a box limit. -/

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

open scoped Classical
open ContinuousLinearMap


theorem limit_zero (c:ℝ):Tendsto (fun e:ℝ=>c*e^2) (𝓝[≠] 0) (𝓝 0):=by
  have h:Continuous (fun e:ℝ=>c*e^2):=by fun_prop
  simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=({0}ᶜ:Set ℝ)))

theorem has_operator (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m):
    ∃ T:End,Tendsto (quotient hr hR ha hm) (𝓝[≠] 0) (𝓝 T):=by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε hε
  let s:={z:ℝ| (weak a hm z≤1/8 ∧ z≠0) ∧ constant a hm*z^2<ε/2}
  have hs:s∈𝓝[≠] (0:ℝ):=(small a hm).and
    ((limit_zero (constant a hm)).eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨quotient hr hR ha hm '' s,image_mem_map hs,?_⟩
  rintro _ ⟨x,⟨⟨u,w⟩,p⟩,rfl⟩ _ ⟨y,⟨⟨v,t⟩,q⟩,rfl⟩
  exact (oscillation hr hR ha hm x u w v t).trans_lt ((add_lt_add p q).trans_eq (add_halves ε))

def limitOp (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m):End:=(has_operator hr hR ha hm).choose

theorem norm_limit:
    Tendsto (quotient hr hR ha hm) (𝓝[≠] 0) (𝓝 (limitOp hr hR ha hm)):=
  (has_operator hr hR ha hm).choose_spec

theorem rate_limit (w:weak a hm e≤1/8) (ne:e≠0):
    ‖quotient hr hR ha hm e-limitOp hr hR ha hm‖≤constant a hm*e^2:=by
  rw [←dist_eq_norm]
  have t:=(limit_zero (constant a hm)).const_add (constant a hm*e^2)
  rw [add_zero] at t
  refine le_of_tendsto_of_tendsto ((tendsto_const_nhds (x:=quotient hr hR ha hm e)).dist
    (norm_limit hr hR ha hm)) t ?_
  filter_upwards [small a hm] with f h
  exact oscillation hr hR ha hm e w ne h.1 h.2

end Volume
end UV.HeatBulk
