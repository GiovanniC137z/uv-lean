import UV.ZeroMassIntegrate
import UV.ZeroMassPerturb

/-! Subtract before integrating. On the common operator domain the nonintegrable leading pieces are exactly equal. What remains is a positive rank-one kernel at each integration variable. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ComplexConjugate InnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Real
variable {gap q g : ℝ} (D : Massive E gap) (χ : E) (hg : 0≤g) (hq : 0≤q)
  {x y : E} (h : D.graph x y)

include hq h

omit [CompleteSpace E] in
theorem Massive.resolve_vector {t : ℝ} (ht : 0<t) :
    D.vector_integrand q (y+(q:ℂ) • x) t =
      (√t)⁻¹ • x - √t • D.res (q+t) x := by
  have hu := add_nonneg hq ht.le
  have he : D.res (q+t) (y+((q+t:ℝ):ℂ) • x) = x := by
    rw [D.res_eq hu]
    exact D.unique hu (D.inverse hu _) (by rw [add_sub_cancel_right]; exact h)
  have hx : y+(q:ℂ) • x = (y+((q+t:ℝ):ℂ) • x)-(t:ℂ) • x := by
    rw [Complex.ofReal_add,add_smul,←add_assoc,add_sub_cancel_right]
  rw [vector_integrand,hx,map_sub,he,map_smul,Complex.coe_smul,smul_sub,smul_smul,
    show (√t)⁻¹*t = √t by
      calc
        _ = (√t)⁻¹ * (√t*√t) := by rw [mul_self_sqrt ht.le]
        _ = √t := inv_mul_cancel_left₀ (sqrt_pos.mpr ht).ne' _]

include hg

def Massive.kernel (χ : E) {g : ℝ} (hg : 0≤g) (q t : ℝ) :=
  √t • (D.res (q+t) - (D.coupled χ hg).res (q+t))

theorem Massive.subtract_core :
    D.root q x (D.radical q (y+(q:ℂ) • x)) ∧
    (D.coupled χ hg).root q x ((D.coupled χ hg).radical q (y+charge χ g x+(q:ℂ) • x)) ∧
    IntegrableOn (fun t => D.kernel χ hg q t x) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), D.kernel χ hg q t x) =
      π • ((D.coupled χ hg).radical q (y+charge χ g x+(q:ℂ) • x) -
        D.radical q (y+(q:ℂ) • x)) := by
  let A := D.coupled χ hg
  let z := y+charge χ g x
  have hz : A.graph x z := by
    change D.graph x (y+charge χ g x-charge χ g x)
    rwa [add_sub_cancel_right]
  obtain ⟨hi,hx,he⟩ := D.vector_root hq h
  obtain ⟨hj,hy,hf⟩ := A.vector_root hq hz
  have hc : (fun t => D.kernel χ hg q t x) =ᵐ[volume.restrict (Ioi 0)]
      fun t => A.vector_integrand q (z+(q:ℂ) • x) t - D.vector_integrand q (y+(q:ℂ) • x) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [D.resolve_vector hq h ht,A.resolve_vector hq hz ht]
    change √t • (D.res (q+t) x - A.res (q+t) x) = _
    rw [smul_sub]
    abel
  refine ⟨hx,hy,(hj.sub hi).congr hc.symm,?_⟩
  rw [integral_congr_ae hc,integral_sub hj hi,hf,he,smul_sub]

end UV.MassShell