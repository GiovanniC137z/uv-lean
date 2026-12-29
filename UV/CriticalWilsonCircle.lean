import UV.CriticalWilsonColumns

/-! Cauchy estimate on the complex polynomial of real jets, taken directly after the limit through all finite sections. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.WilsonCharge UV.SectorPlane
variable {I:Type} [DecidableEq I]

theorem along (Q:ℂ→TraceKernel I) (h:Differentiable ℂ Q) :
    Differentiable ℂ (restoredHS ∘ Q):=by
  have h1 : Differentiable ℂ (fun z=>(Q z).1) := h.fst
  have h2 : Differentiable ℂ (fun z=>(Q z).2) := h.snd
  have hc (i j:I): DifferentiableOn ℂ (fun z=>matrixEntry (Q z).2 i j) univ :=
    ((entryFunctional i j).differentiable.comp h2).differentiableOn
  have hm:=(hs_holomorphic_derivatives isOpen_univ h2.continuous.continuousOn hc).1
  exact h1.cexp.mul (differentiableOn_univ.mp hm)

theorem circle_bound {f:ℝ→TraceKernel I} (hf:ContDiff ℝ ∞ f) (x:ℝ) (n:ℕ)
    {S L:ℝ} (hs:0<S)
    (circ:∀ z:ℂ, ‖z‖=S⁻¹ → ‖restoredHS (sourceTaylor f x n z)‖≤exp (L/2)):
    ‖iteratedDeriv n (restoredHS ∘ f) x‖≤(n.factorial:ℝ)*S^n*exp (L/2):=by
  rw [(smooth_restored_weight hf).2.1,chargeResponse]
  have h:=along _ (source_taylor_holo f x n)
  have c:=pole_cauchy_coefficient_bound (inv_pos.mpr hs) h.differentiableOn
    (fun z hz=>circ z (mem_sphere_zero_iff_norm.mp hz)) n
  simp only [poleTaylorCoeff,norm_div,Complex.norm_natCast,inv_inv] at c
  have fn : (0:ℝ)<n.factorial := by exact_mod_cast Nat.factorial_pos n
  exact ((div_le_iff₀ fn).mp c).trans_eq (by ring)


end UV.CriticalWilson
