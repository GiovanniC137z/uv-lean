import UV.RayProject
import UV.RayCosine
import UV.RayScalar

/-! Take absolute values before averaging the vector of loop projections. The norm of that mean gives the sharp Frobenius bound directly. -/

noncomputable section
open Filter Set Real MeasureTheory
open scoped Topology RealInnerProductSpace Pointwise
namespace UV.RayMargin
variable {ι : Type*} [Fintype ι] {L : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin L)
local notation "K" => EuclideanSpace ℝ (Fin L × Fin 4)


theorem mean_lift (k : K) : c4*‖k‖ ≤ ∫ t,‖project k t‖ ∂uniform := by
  have hi := (continuous_magnitudes k).integrable_of_hasCompactSupport
    (μ:=uniform) (HasCompactSupport.of_compactSpace _)
  have he : (∫ t,magnitudes k t ∂uniform) = c4 • size k := by
    ext j
    let P : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) j
    change P _ = _
    rw [←P.integral_comp_comm hi]
    exact cosine_norm (row k j)
  have h := norm_integral_le_integral_norm (magnitudes k) (μ:=uniform)
  rw [he,norm_smul,Real.norm_of_nonneg c4_pos.le,size_norm] at h
  simpa only [magnitudes_norm] using h

def score (C : Matrix ι (Fin L) ℝ) (h : ι → ℝ) (k : K) :=
  ∑ i,h i * ‖residualRouting C i k‖

theorem mean_score (C : Matrix ι (Fin L) ℝ) (h : ι → ℝ) (k : K) :
    Integrable (fun t => g (rows C) h (project k t)) uniform ∧
    c4*score C h k=(∫ t,g (rows C) h (project k t) ∂uniform) := by
  simp only [g,projected]
  have hi := fun i => (projection_integrable (residualRouting C i k)).const_mul (h i)
  refine ⟨integrable_finset_sum _ (fun i _ => hi i),?_⟩
  rw [integral_finset_sum _ (fun i _ => hi i),score,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,cosine_norm]
  ring

theorem lift (C : Matrix ι (Fin L) ℝ) (h : ι → ℝ) (k : K)
    {a : ℝ} (ha : 0≤a) (hl : ∀ x, a*‖x‖ ≤ g (rows C) h x) :
    (c4*score C h k=(∫ t,g (rows C) h (project k t) ∂uniform)) ∧
    (a*(∫ t,‖project k t‖ ∂uniform) ≤ c4*score C h k) ∧
    a*‖k‖≤score C h k := by
  obtain ⟨hi,he⟩ := mean_score C h k
  have hq : Integrable (fun t => ‖project k t‖) uniform :=
    (continuous_projection k).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb := integral_mono (hq.const_mul a) hi (fun t => hl (project k t))
  rw [integral_const_mul,←he] at hb
  refine ⟨he,hb,(mul_le_mul_iff_right₀ c4_pos).mp ?_⟩
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (mean_lift k) ha).trans hb

end UV.RayMargin
