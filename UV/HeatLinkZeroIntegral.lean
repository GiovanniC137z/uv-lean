import UV.HeatLinkPhysicalCollar
import UV.GaussianSymbol
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! The zero-transfer log Hessian. The two terms of the scalar quotient
rule are separately integrable, so integration by parts gives a genuine
cancellation, including for two different polarization directions. -/
noncomputable section
open Real MeasureTheory UV.SectorPlane
open scoped SchwartzMap RealInnerProductSpace
namespace UV.HeatLinkDeterminant
abbrev K := OSFourSpace
def hessian (f : K → ℝ) (u v k : K) :=
  fderiv ℝ (fun p => fderiv ℝ f p u) k v

private theorem product_integrable (f g : 𝓢(K,ℝ)) :
    Integrable (fun k => f k * g k) :=
  (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) g.hasTemperateGrowth f).integrable

private theorem quotient_integrable (f : 𝓢(K,ℝ)) (hf : ∀ k, 0 ≤ f k)
    {g : K → ℝ} (hg : Integrable g) (n : ℕ) :
    Integrable (fun k => (1 + f k)⁻¹ ^ n * g k) := by
  apply hg.norm.mono' (((measurable_const.add f.continuous.measurable).inv.pow_const n).aestronglyMeasurable.mul
    hg.aestronglyMeasurable)
  filter_upwards with k
  rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr (add_nonneg zero_le_one (hf k))) _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀
    (inv_nonneg.mpr (add_nonneg zero_le_one (hf k)))
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (hf k))))

theorem log_hessian_zero (f : 𝓢(K,ℝ)) (hf : ∀ k, 0 ≤ f k) (u v : K) :
    Integrable (hessian (fun k => log (1 + f k)) u v) ∧
      (∫ k, hessian (fun p => log (1 + f p)) u v k) = 0 := by
  let g := SchwartzMap.pderivCLM ℝ u f
  let h := SchwartzMap.pderivCLM ℝ v f
  let d := SchwartzMap.pderivCLM ℝ v g
  let F := fun k => (1+f k)⁻¹
  have hp (k) : 1+f k ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one (hf k)).ne'
  have hd (k) : HasFDerivAt (fun x => 1 + f x) (fderiv ℝ f k) k :=
    f.differentiableAt.hasFDerivAt.const_add _
  have hF (k) : HasFDerivAt F ((-1/(1+f k)^2) • fderiv ℝ f k) k :=
    ((hasDerivAt_id' _).fun_inv (hp k)).comp_hasFDerivAt k (hd k)
  have hlog : (fun k => fderiv ℝ (fun p => log (1+f p)) k u) = fun k => F k * g k := by
    funext k
    rw [((hd k).log (hp k)).fderiv]
    rfl
  have ha : Integrable (fun k => fderiv ℝ F k v * g k) := by
    apply (quotient_integrable f hf (product_integrable h g) 2).neg.congr
    filter_upwards with k
    rw [(hF k).fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul]
    change -((1+f k)⁻¹^2*(h k*g k)) = -1/(1+f k)^2 * h k * g k
    rw [inv_pow]
    ring
  have hb : Integrable (fun k => F k * fderiv ℝ g k v) := by
    simpa only [pow_one] using quotient_integrable f hf d.integrable 1
  have hc : Integrable (fun k => F k * g k) := by
    simpa only [pow_one] using quotient_integrable f hf g.integrable 1
  have eq : hessian (fun k => log (1 + f k)) u v =
      fun k => F k * fderiv ℝ g k v + fderiv ℝ F k v * g k := by
    funext k
    rw [hessian,hlog,((hF k).fun_mul g.differentiableAt.hasFDerivAt).fderiv]
    simp [(hF k).fderiv,mul_comm,add_comm]
  rw [eq,integral_add hb ha,integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ha hb hc
    (fun k => (hF k).differentiableAt) (fun _ => g.differentiableAt),neg_add_cancel]
  exact ⟨hb.add ha,rfl⟩
end UV.HeatLinkDeterminant
