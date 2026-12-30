import UV.NormalModeField
import UV.NormalModeAverage

/-! Cube readout uses one common Gaussian family. Its exact expectation is determined by the product precision in every normal dimension. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.NormalCovariance
open UV.SectorPlane UV.NormalPrecision UV.RootMagneticPhysicalFourier UV.RevisionSpectrum
variable {d : ℕ} {z L : ℝ}



open UV.SlabPhoton UV.SlabPhoton.Vacuum UV.OpticalMoment.SlabOrder

variable {I : Type} (b : HilbertBasis I ℝ (Signals d)) {p : OSFourSpace}
def readout (hp : p≠0) (L : ℝ) (u : OSFourSpace) := average L (fun r => U b hp r u)

theorem readout_eq (hp : p≠0) (L : ℝ) (u : OSFourSpace) :
    readout b hp L u=realise b (average L (fun r : Fin d → ℝ =>
      observed (sqpos hp) p (WithLp.toLp 2 r) u)) := by
  unfold readout average
  simp_rw [observed_eq]
  rw [LinearIsometry.integral_comp_comm,map_smul]

theorem readout_law [Countable I] {J : Type} (hp : p≠0) (L : ℝ)
    (s : Finset J) (u : J → OSFourSpace) (c : J → ℝ) (a : ℝ) :
    (∫ ω,character (a*(∑ j ∈ s,c j • readout b hp L (u j)) ω) ∂white I)=
      Complex.exp ((-(a^2*‖∑ j ∈ s,c j • average L (fun r : Fin d → ℝ =>
        observed (sqpos hp) p (WithLp.toLp 2 r) (u j))‖^2)/2:ℝ):ℂ) := by
  simp_rw [readout_eq]
  exact joint b s (fun j => average L (fun r : Fin d → ℝ => observed (sqpos hp) p
    (WithLp.toLp 2 r) (u j))) c a

theorem readout_gram (hp : p ≠ 0) (hL : 0<L) (u v : OSFourSpace) :
    ⟪readout b hp L u,readout b hp L v⟫ =
      ⟪u,projected p v⟫/(2*‖p‖^2)*wilsonVisitMultiplier L (‖p‖^2)^d := by
  refine averaged hL ?_ ?_ (fun r s => full b hp r s u v)
  · exact feature_int _ _ (fun r s => full b hp r s u u)
  · exact feature_int _ _ (fun r s => full b hp r s v v)

theorem readout_covariance (hp : p≠0) (hL : 0<L) (u v : UnitVector OSFourSpace) :
    (∫ ω,readout b hp L u.val ω * readout b hp L v.val ω ∂white I) =
      wilsonTransverseEntry u v p/(2*‖p‖^2)*wilsonVisitMultiplier L (‖p‖^2)^d := by
  refine Eq.trans ?_ (readout_gram b hp hL u.val v.val)
  rw [L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun ω => by simp [RCLike.inner_apply,mul_comm])

end UV.NormalCovariance
