import UV.PhotonHalfMixed
/-! Packets are transverse components in any measurable polarization frame.
The measure may be dπ on momentum space or a single-mode test. -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped RealInnerProductSpace
namespace UV.PhotonHalf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Measure K} {u v : K → E}

def packet (ρ : Measure K) (u : K → E) :=
  AEStronglyMeasurable u ρ ∧ Integrable (fun k => ‖u k‖^2 / (2*‖k‖)) ρ

def g (t : ℝ) (k : K) := exp (-‖k‖ * |t|)
def damp (t : ℝ) (u : K → E) (k : K) := g t k • u k

theorem gu (t : ℝ) (k : K) : 0 ≤ g t k ∧ g t k ≤ 1 := by
  exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (norm_nonneg _)) (abs_nonneg _))⟩

theorem shrink (t : ℝ) (hu : packet ρ u) : packet ρ (damp t u) := by
  have hm : Continuous (g t) := by unfold g; fun_prop
  have hs : AEStronglyMeasurable (damp t u) ρ := hm.aestronglyMeasurable.smul hu.1
  refine ⟨hs,hu.2.mono' ((hs.norm.aemeasurable.pow_const 2).div (by fun_prop)).aestronglyMeasurable ?_⟩
  filter_upwards with k
  rw [Real.norm_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [damp,norm_smul,Real.norm_of_nonneg (gu _ _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (gu t k).2

def raw (u v : K → E) (t s : ℝ) (k : K) :=
  g (t-s) k / (2*‖k‖) * ⟪u k,v k⟫

theorem abs_raw (hu : packet ρ u) (hv : packet ρ v) (t s : ℝ) :
    Integrable (raw u v t s) ρ := by
  have hm : Continuous (g (t-s)) := by unfold g; fun_prop
  have hc : AEStronglyMeasurable (raw u v t s) ρ :=
    (hm.aemeasurable.div (by fun_prop : AEMeasurable (fun k : K => 2*‖k‖) ρ)).aestronglyMeasurable.mul (hu.1.inner hv.1)
  refine (hu.2.add hv.2).mono' hc ?_
  filter_upwards with k
  rw [raw,norm_mul,Real.norm_of_nonneg (div_nonneg (gu _ _).1 (by positivity)),
    div_mul_eq_mul_div,Pi.add_apply,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (mul_le_of_le_one_left (norm_nonneg _) (gu _ _).2).trans ?_
  refine (norm_inner_le_norm (𝕜:=ℝ) (u k) (v k)).trans ?_
  nlinarith [sq_nonneg (‖u k‖-‖v k‖)]

end UV.PhotonHalf
