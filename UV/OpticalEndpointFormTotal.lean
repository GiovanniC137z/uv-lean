import UV.OpticalEndpointFormChart
import UV.NeutralTipRadialForm

/-! Density in the full Hilbert space follows by testing against compact scalar functions and a dense set of fibre directions. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open scoped ComplexInnerProductSpace
variable {V S:Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {π₀:V→ₗ[ℂ] S}

namespace Chart
variable (d:Chart)

variable [CompleteSpace S]
theorem total (h:DenseRange π₀):DenseRange (d.lift π₀):=by
  change Dense ((LinearMap.range (d.lift π₀):Submodule ℂ (Space S)):Set (Space S))
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  let g:=fun r:ℝ=>√(d.f r) • y r
  have gy:Integrable g dr:=((Lp.memLp y).integrable (by norm_num : 1≤(2:ℝ≥0∞))).smul_of_top_right (𝕜:=ℝ) d.root_mem
  have a:∀ᵐ r ∂dr,r∈interval→g r=0:=by
    apply (show IsOpen interval from isOpen_Ioo).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (gy.locallyIntegrable.locallyIntegrableOn _)
    intro f hf cf sf
    have p:scalarTest (fun r=>(f r:ℂ)):=by
      refine ⟨Complex.ofRealCLM.contDiff.comp hf,?_⟩
      refine Subset.trans (closure_mono ?_) sf
      intro r n e
      exact n (by simp [e])
    have i:Integrable (fun r=>f r • g r) dr:=
      gy.smul_of_top_right (𝕜:=ℝ) (hf.continuous.memLp_of_hasCompactSupport cf)
    apply ext_inner_left ℂ
    intro z
    refine h.induction_on (p:=fun u=>⟪u,∫ r,f r • g r ∂dr⟫=⟪u,(0:S)⟫) z
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro v
    have b:⟪d.lift π₀ (tensor p v),y⟫=0:=(Submodule.mem_orthogonal _ y).mp hy _ ⟨_,rfl⟩
    rw [L2.inner_def] at b
    rw [inner_zero_right,←integral_inner i]
    refine (integral_congr_ae ?_).trans b
    filter_upwards [d.lift_rep π₀ (tensor p v)] with r e
    rw [e]
    simp only [g,field,wave,tensor,map_smul,←Complex.coe_smul,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal]
    ring
  apply Lp.ext
  filter_upwards [a,radial_ae,Lp.coeFn_zero S 2 dr] with r e hr h0
  rw [h0]
  exact (smul_eq_zero.mp (e hr)).resolve_left (sqrt_pos.mpr (d.pos hr)).ne'


end Chart

end UV.WilsonForm
