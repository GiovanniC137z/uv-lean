import UV.ZeroMassPositive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

/-! The bounded inverse is a single spectral coordinate for the positive graph. Compute every resolvent in its real continuous functional calculus. -/

noncomputable section
open Filter Set
open scoped Topology ComplexConjugate InnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {gap t : ℝ} (D : Massive E gap) (ht : 0≤t)

theorem Massive.base_star : IsSelfAdjoint D.base :=
  (D.positive (le_refl (0:ℝ))).isSelfAdjoint

theorem Massive.bounds {s : ℝ} (hs : s ∈ spectrum ℝ D.base) :
    0 ≤ s ∧ s ≤ gap⁻¹ := by
  have hn := SpectrumRestricts.nnreal_iff.mp
    (D.positive (le_refl (0:ℝ))).spectrumRestricts s hs
  refine ⟨hn,?_⟩
  have h := spectrum.norm_le_norm_mul_of_mem hs
  rw [Real.norm_of_nonneg hn] at h
  have he : ‖D.base‖ ≤ gap⁻¹ := by simpa only [add_zero] using D.opNorm (le_refl (0:ℝ))
  exact h.trans ((mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans he)

def ratio (t s : ℝ) : ℝ := s / (1+t*s)

theorem ratio_on {S : Set ℝ} (hs : ∀ s ∈ S,0 ≤ s) (ht : 0 ≤ t) :
    ContinuousOn (ratio t) S :=
  continuousOn_id.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    (fun s h => (add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht (hs s h))).ne')

theorem Massive.ratio_cont (ht : 0 ≤ t) :
    ContinuousOn (ratio t) (spectrum ℝ D.base) :=
  ratio_on (fun _ h => (D.bounds h).1) ht

include ht

theorem Massive.ratio_equation :
    let B := D.base
    let A := cfc (ratio t) B
    A + t • (B * A) = B := by
  have h := D.ratio_cont ht
  have hi := D.base_star
  have hi' : ContinuousOn (fun x : ℝ => x) (spectrum ℝ D.base) := continuousOn_id
  have hx : D.base * cfc (ratio t) D.base = cfc (fun x => x * ratio t x) D.base := by
    rw [cfc_mul _ _ _ hi' h,cfc_id' ℝ _ hi]
  dsimp only
  rw [hx,←cfc_const_mul t _ _ (hi'.mul h),←cfc_add (a:=D.base) (f:=ratio t) (g:=fun x => t*(x*ratio t x))
    (hf:=h) (hg:=continuousOn_const.mul (hi'.mul h))]
  refine Eq.trans (cfc_congr ?_) (cfc_id' ℝ _ hi)
  intro x h'
  have hn := (add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht (D.bounds h').1)).ne'
  dsimp only [ratio]
  rw [show x / (1+t*x) + t * (x * (x / (1+t*x))) = (1+t*x) * (x / (1+t*x)) by ring,
    mul_div_cancel₀ _ hn]

theorem Massive.ratio_operator :
    D.R ht = cfc (ratio t) D.base := by
  ext f
  apply D.unique ht (D.inverse ht f)
  let A := cfc (ratio t) D.base
  have he : A f + (t:ℂ) • D.base (A f) = D.base f := by
    rw [Complex.coe_smul]
    exact DFunLike.congr_fun (D.ratio_equation ht) f
  have hk : D.base (f-(t:ℂ) • A f) = A f := by
    rw [map_sub,map_smul,←he,add_sub_cancel_right]
  have hx := D.at_base (f-(t:ℂ) • A f)
  rw [hk] at hx
  exact hx

end UV.MassShell