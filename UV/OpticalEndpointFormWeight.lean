import UV.OpticalEndpointFormCharged

/-! Multiplication by a real radial weight on the Friedrichs test space. No smooth extension across a boundary is needed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Decay
open Band
variable {V S:Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {π₀:V→ₗ[ℂ] S} {n b:Form V} {d:Chart} {s:ℝ}

structure Weight where
  w:ℝ→ℝ
  c:ContDiffOn ℝ ∞ w interval
  D:ℝ
  nn:0≤D
  value:∀ r∈interval,|w r|≤D
  slope:∀ r∈interval,|deriv w r|≤D

namespace Weight
variable (W:Weight)
theorem dw {r:ℝ} (hr:r∈interval):HasDerivAt W.w (deriv W.w r) r:=
  ((W.c.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt

theorem acts {f:ℝ→ℂ} (h:scalarTest f):scalarTest (fun r=>(W.w r:ℂ)*f r):=by
  refine ⟨contDiff_iff_contDiffAt.mpr fun r=>?_,tsupport_mul_subset_right.trans h.2⟩
  by_cases a:r∈tsupport f
  · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp r
      (W.c.contDiffAt (isOpen_Ioo.mem_nhds (h.2 a)))).mul h.1.contDiffAt
  apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp a] with x hx
  change f x=0 at hx
  rw [hx,mul_zero]

def applyTo (x:C V):C V:=⟨fun r=>(W.w r:ℂ) • x.val r,by
  obtain ⟨x,h⟩:=x
  dsimp only
  induction h using Submodule.span_induction with
  | mem x h=>
    obtain ⟨f,v,a,rfl⟩:=h
    exact Submodule.subset_span ⟨_,v,W.acts a,funext fun _=>(mul_smul ..).symm⟩
  | zero=>simp only [Pi.zero_apply,smul_zero];exact (radialCore V).zero_mem
  | add x y _ _ p q=>
    simpa only [Pi.add_apply,smul_add,Pi.add_def] using (radialCore V).add_mem p q
  | smul c x _ p=>
    simpa only [Pi.smul_apply,smul_comm (↑(W.w _):ℂ) c,Pi.smul_def] using (radialCore V).smul_mem c p⟩

variable (π₀)
theorem scalar (x:C V) (r:ℝ):
    wave π₀ (W.applyTo x) r=(W.w r:ℂ) • wave π₀ x r:=map_smul π₀ _ _
theorem slope_at (x:C V) {r:ℝ} (h:r∈interval):
    deriv (wave π₀ (W.applyTo x)) r=
      (W.w r:ℂ) • deriv (wave π₀ x) r+(↑(deriv W.w r):ℂ) • wave π₀ x r:=by
  have t:=((W.dw h).smul (wave_deriv π₀ x r))
  rw [show wave π₀ (W.applyTo x)=W.w • wave π₀ x by
    funext z;exact (W.scalar π₀ x z).trans (Complex.coe_smul ..),t.deriv,Complex.coe_smul,Complex.coe_smul]
end Weight

end Decay

end UV.WilsonForm
