import UV.NormalModeCube
import Mathlib.MeasureTheory.Function.L2Space

/-! The averaged observable is a Bochner integral in the common Hilbert space. Its covariance uses the full paired kernel. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.NormalCovariance
open UV.SectorPlane UV.NormalPrecision UV.RootMagneticPhysicalFourier UV.RevisionSpectrum
variable {d : ℕ} {z L : ℝ}


variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

def average (L : ℝ) (F : (Fin d → ℝ) → K) := (L^d)⁻¹ • ∫ r,F r ∂box L d

omit [CompleteSpace K] in
theorem feature_cont {F : (Fin d → ℝ) → K} {D : ℝ} (z : ℝ)
    (h : ∀ r s, ⟪F r,F s⟫=D*exp (-z*∑ i,|r i-s i|)) :
    Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro r
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hn (s : Fin d → ℝ) :
      dist (F s) (F r) = √(2*D-2*(D*exp (-z*∑ i,|s i-r i|))) := by
    rw [dist_eq_norm,←Real.sqrt_sq (norm_nonneg _),norm_sub_sq_real,← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq (F r),h,h,h]
    simp only [sub_self,abs_zero,Finset.sum_const_zero,mul_zero,exp_zero,mul_one]
    congr 1
    ring
  have hc : Continuous (fun s : Fin d → ℝ => √(2*D-2*(D*exp (-z*∑ i,|s i-r i|)))) := by fun_prop
  simp_rw [hn]
  simpa using hc.tendsto r

omit [CompleteSpace K] in
theorem feature_int {F : (Fin d → ℝ) → K} {D : ℝ} (z L : ℝ)
    (h : ∀ r s, ⟪F r,F s⟫=D*exp (-z*∑ i,|r i-s i|)) :
    Integrable F (box L d) := by
  refine (integrable_const (‖F 0‖)).mono' (feature_cont z h).aestronglyMeasurable ?_
  filter_upwards with r
  refine le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (norm_nonneg _) ?_
  simp [←real_inner_self_eq_norm_sq,h]

theorem averaged (hL : 0<L) {F G : (Fin d → ℝ) → K}
    (hf : Integrable F (box L d)) (hg : Integrable G (box L d)) {D : ℝ}
    (h : ∀ r s, ⟪F r,G s⟫=D*exp (-z*∑ i,|r i-s i|)) :
    ⟪average L F,average L G⟫=D*wilsonVisitMultiplier L z^d := by
  rw [average,average,real_inner_smul_left,real_inner_smul_right,real_inner_comm,
    ← integral_inner hf]
  have aux (r : Fin d → ℝ) : ⟪∫ s,G s ∂box L d,F r⟫=
      D*(∫ s,exp (-z*∑ i,|r i-s i|) ∂box L d) := by
    rw [real_inner_comm,← integral_inner hg,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall (h r))
  simp_rw [aux]
  rw [integral_const_mul]
  rw [←cube hL z d]
  ring

end UV.NormalCovariance
