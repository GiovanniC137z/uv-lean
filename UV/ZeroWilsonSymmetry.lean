import UV.ZeroWilsonIntegral
import UV.ContinueWilsonSpinRotation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Clifford covariance of the physical Wilson integrals.  A reflection
acts on the momentum grid, the endpoints, both unit probes and the
massive inverse together.  We work before taking the real spin trace. -/

noncomputable section
open MeasureTheory UV.SectorPlane UV.WilsonCharge UV.HeatLinkMarks UV.RelativeSoft
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace UV.MarkedRay

set_option maxHeartbeats 1200000

abbrev Motion := OSFourSpace ≃ₗᵢ[ℝ] OSFourSpace

structure SpinAction (L : Motion) where
  a : DiracMatrix
  b : DiracMatrix
  ab : a * b = 1
  ba : b * a = 1
  intertwine : ∀ x, diracSlash (L x) * a = a * diracSlash x

theorem spin_action (L : Motion) : Nonempty (SpinAction L) := by
  obtain ⟨a,b,hab,hba,hi⟩ := wilson_spin_orthogonal_implementation L
  exact ⟨⟨a,b,hab,hba,hi⟩⟩

variable {L : Motion} (S : SpinAction L)

def rotate : DiracMatrix ≃L[ℂ] DiracMatrix :=
  LinearEquiv.toContinuousLinearEquiv (show DiracMatrix ≃ₗ[ℂ] DiracMatrix from
    { toFun := fun X => S.a * X * S.b
      invFun := fun X => S.b * X * S.a
      map_add' := by intros; simp only [mul_add,add_mul]
      map_smul' := by intros; simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc]
      left_inv := by
        intro X
        change S.b * (S.a * X * S.b) * S.a = X
        rw [← mul_assoc, ← mul_assoc, S.ba, one_mul, mul_assoc, S.ba, mul_one]
      right_inv := by
        intro X
        change S.a * (S.b * X * S.a) * S.b = X
        rw [← mul_assoc, ← mul_assoc, S.ab, one_mul, mul_assoc, S.ab, mul_one] })

theorem rotate_one : rotate S 1 = 1 := by
  change S.a * 1 * S.b = 1
  rw [mul_one, S.ab]

theorem rotate_mul (X Y : DiracMatrix) : rotate S (X * Y) = rotate S X * rotate S Y := by
  change S.a * (X * Y) * S.b = S.a * X * S.b * (S.a * Y * S.b)
  simp only [mul_assoc]
  rw [← mul_assoc S.b S.a, S.ba, one_mul]

theorem rotate_trace (X : DiracMatrix) : (rotate S X).trace = X.trace := by
  change (S.a * X * S.b).trace = X.trace
  rw [Matrix.trace_mul_comm _ S.b, ← mul_assoc, S.ba, one_mul]

theorem rotate_slash (z : OSFourSpace) : rotate S (diracSlash z) = diracSlash (L z) := by
  change S.a * diracSlash z * S.b = _
  rw [← S.intertwine, mul_assoc, S.ab, mul_one]

theorem rotate_massive {m : ℝ} (hm : 0 < m) (k : OSFourSpace) :
    rotate S (propagator m 0 k) = propagator m 0 (L k) := by
  simp only [relative_chord_free_leg hm, freeDiracPropagator, freeDiracNumerator, L.norm_map,
    map_smul, map_add, rotate_slash, rotate_one]

theorem rotate_kernel (σ : ℝ) (z : OSFourSpace) :
    rotate S (spinKernel σ z) = spinKernel σ (L z) := by
  simp only [spinKernel, density_eq, L.norm_map, ← Complex.coe_smul, map_smul, rotate_slash]

theorem rotate_phase (L : Motion) (k z : OSFourSpace) : phase (L k) (L z) = phase k z := by
  simp only [phase, L.inner_map_map]

theorem rotate_mark {u v : UnitVector OSFourSpace} {c : ℝ}
    (hu : v.val = c • L u.val) (p z : OSFourSpace) :
    chordLeg v (L p) 0 (L z) = (c : ℂ) * chordLeg u p 0 z := by
  simp only [chordLeg, zero_add, hu, real_inner_smul_right, L.inner_map_map, ← map_smul,
    rotate_phase, Complex.ofReal_mul]
  ring

/-- Fourier transform with an arbitrary scalar factor, so the same
identity applies to a pair of marks on a single contact. -/
def physicalIntegral (m σ : ℝ) (k : OSFourSpace) (f : OSFourSpace → ℂ) :=
  propagator m 0 k * ∫ z, f z • spinKernel σ z

theorem rotate_integral {m : ℝ} (hm : 0 < m) (σ : ℝ) (k : OSFourSpace)
    {f g : OSFourSpace → ℂ} {c : ℂ} (h : ∀ z, g (L z) = c * f z) :
    physicalIntegral m σ (L k) g = c • rotate S (physicalIntegral m σ k f) := by
  unfold physicalIntegral
  rw [← L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding
    (fun z => g z • spinKernel σ z), rotate_mul, rotate_massive S hm,
    ← (rotate S).integral_comp_comm, ← mul_smul_comm, ← integral_smul]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    simp only [h, map_smul, rotate_kernel, smul_smul]

end UV.MarkedRay
