import UV.ZeroMassOrbit
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Positive spectrum in Fourier-test form. Every integrable test that annihilates all scalar characters above the threshold annihilates the unitary action on the full Hilbert space. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ComplexConjugate InnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {gap : ℝ} (D : Massive E gap)
  {X : Type} [MeasurableSpace X] {μ : Measure X} {g : X → ℂ}
  {s : X → ℝ} (hg : Integrable g μ) (hs : AEStronglyMeasurable s μ)

theorem Massive.signal_norm (t : ℝ) : ‖D.signal t‖ ≤ ‖D.base‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr ?_
  intro z
  change ‖damp t z.val‖ ≤ _
  rw [damp_norm]
  exact (spectrum.norm_le_norm_mul_of_mem z.property).trans
    (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)

include hg hs

theorem Massive.signal_int :
    Integrable (fun x => g x • D.signal (s x)) μ := by
  apply (hg.norm.mul_const ‖D.base‖).mono'
    (hg.aestronglyMeasurable.smul (D.signal_cont.comp_aestronglyMeasurable hs))
  exact ae_of_all _ fun x => (norm_smul _ _).le.trans
    (mul_le_mul_of_nonneg_left (D.signal_norm _) (norm_nonneg _))

theorem Massive.orbit_int (u : E) :
    Integrable (fun x => g x • D.U (s x) u) μ := by
  apply (hg.norm.mul_const ‖u‖).mono'
    (hg.aestronglyMeasurable.smul ((D.orbit u).comp_aestronglyMeasurable hs))
  exact ae_of_all _ fun x => by rw [norm_smul,D.isometry]

theorem Massive.fourier_action (u : E) :
    D.base (∫ x,g x • D.U (s x) u ∂μ) =
      cfcL (R:=ℂ) D.base_star.isStarNormal (∫ x,g x • D.signal (s x) ∂μ) u := by
  let L := cfcL (R:=ℂ) D.base_star.isStarNormal
  have ha (t : ℝ) : D.base (D.U t u) = L (D.signal t) u := by
    rw [show D.base (D.U t u) = D.U t (D.base u) from
      DFunLike.congr_fun (D.commute t (Commute.refl D.base)).eq.symm u,D.core_action]
    exact DFunLike.congr_fun (cfc_eq_cfcL D.base_star.isStarNormal (damp_each t).continuousOn) u
  have hi := D.signal_int hg hs
  rw [←D.base.integral_comp_comm (D.orbit_int hg hs u),←L.integral_comp_comm hi,
    ContinuousLinearMap.integral_apply (L.integrable_comp hi)]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [map_smul,map_smul,ha,ContinuousLinearMap.smul_apply])

theorem Massive.positive_spectrum
    (h : ∀ m : ℝ,Real.sqrt gap ≤ m →
      (∫ x,g x * Complex.exp (((s x*m:ℝ):ℂ)*Complex.I) ∂μ) = 0) (u : E) :
    (∫ x,g x • D.U (s x) u ∂μ) = 0 := by
  have hz : (∫ x,g x • D.signal (s x) ∂μ) = 0 := by
    ext z
    rw [ContinuousMap.integral_apply (D.signal_int hg hs)]
    change (∫ x,g x * damp (s x) z.val ∂μ) = 0
    by_cases e : z.val=0
    · simp [damp,e]
    simp_rw [damp,charM,mul_left_comm (g _) z.val]
    rw [integral_const_mul,h _ (D.threshold z e),mul_zero]
  apply D.inj (le_refl (0:ℝ))
  change D.base _ = D.base 0
  rw [D.fourier_action hg hs u,hz,map_zero,map_zero,ContinuousLinearMap.zero_apply]

end UV.MassShell