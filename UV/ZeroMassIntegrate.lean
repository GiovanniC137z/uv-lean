import UV.ZeroMassRadical

/-! The Bochner integral for the inverse square root. The scalar identity is integrated on the entire compact spectrum before applying the continuous functional calculus. The operator integral is absolutely convergent. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ComplexConjugate InnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Real
variable {gap q : ℝ} (D : Massive E gap) (hq : 0≤q)

include hq

theorem Massive.integrated :
    (∫ t in Ioi (0:ℝ), D.stieltjes q t) =
      π • (⟨_,(D.ratio_cont hq).sqrt.restrict⟩ : C(spectrum ℝ D.base,ℝ)) := by
  ext x
  rw [ContinuousMap.integral_apply (D.stieltjes_integrable hq)]
  refine Eq.trans ?_ (ratio_scalar (D.bounds x.property).1 hq)
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change (√t)⁻¹ * (x.val / (1 + max (q+t) 0 * x.val)) = _
  rw [max_eq_left (add_nonneg hq (le_of_lt ht))]

theorem Massive.radical_integral :
    let F := fun t : ℝ => (√t)⁻¹ • D.res (q+t)
    IntegrableOn F (Ioi 0) ∧ (∫ t in Ioi (0:ℝ),F t) = π • D.radical q := by
  intro F
  let L := cfcL (R:=ℝ) D.base_star
  have he : F = fun t => L (D.stieltjes q t) := by
    funext t
    simp only [F,L,stieltjes,map_smul,D.eval_res]
  rw [he]
  have hi := D.stieltjes_integrable hq
  refine ⟨L.integrable_comp hi,?_⟩
  rw [L.integral_comp_comm hi,D.integrated hq,map_smul,radical,max_eq_left hq]
  exact congrArg (π • ·) (cfc_eq_cfcL D.base_star (D.ratio_cont hq).sqrt).symm

def Massive.vector_integrand (q : ℝ) (v : E) (t : ℝ) := (√t)⁻¹ • D.res (q+t) v

theorem Massive.vector_root {x y : E} (h : D.graph x y) :
    let z := y+(q:ℂ) • x
    IntegrableOn (D.vector_integrand q z) (Ioi 0) ∧
      D.root q x (D.radical q z) ∧
      (∫ t in Ioi (0:ℝ), D.vector_integrand q z t) = π • D.radical q z := by
  intro z
  have hz : D.graph x (z-(q:ℂ) • x) := by rw [show z=y+(q:ℂ) • x from rfl,add_sub_cancel_right]; exact h
  have hi := D.radical_integral hq
  refine ⟨(ContinuousLinearMap.apply ℂ E z).integrable_comp hi.1,?_,?_⟩
  · change (D.radical q * D.radical q) z=x
    rw [D.radical_square,D.res_eq hq]
    exact D.unique hq (D.inverse hq z) hz
  · exact (ContinuousLinearMap.integral_apply hi.1 z).symm.trans
      (DFunLike.congr_fun hi.2 z)

end UV.MassShell