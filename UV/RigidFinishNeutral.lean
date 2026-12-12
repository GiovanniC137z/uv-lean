import UV.RigidFinishSpectrum
import UV.ContinueRigidSphereRadial
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Neutral one-photon block at fixed momentum

The two components of the magnetic vector are obtained from the transverse
polarizations by the Fourier curl. The common phase i cancels from the Gram
matrix. All times and energies refer to the same sector plane.
-/

noncomputable section
open MeasureTheory Set Real Matrix
open scoped ENNReal RealInnerProductSpace

namespace UV.RigidFinish

open UV.SectorPlane UV.ContinueRigidLaw

abbrev Photon := EuclideanSpace ℝ (Fin 2)

def spatialCross (u v : Spatial) : Spatial :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v))

private theorem inner_dot (u v : Spatial) :
    ⟪u, v⟫ = (WithLp.ofLp u) ⬝ᵥ (WithLp.ofLp v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

theorem transverse_curl_gram (q p : Spatial) (n : Direction) :
    ⟪spatialCross q n, spatialCross p n⟫ =
      ⟪q,p⟫ - ⟪q,(n : Spatial)⟫ * ⟪(n : Spatial),p⟫ := by
  rw [inner_dot]
  unfold spatialCross
  rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, cross_dot_cross,
    ← inner_dot, ← inner_dot, ← inner_dot, ← inner_dot,
    real_inner_self_eq_norm_sq, n.2, one_pow, mul_one]

private theorem curl_perp (q : Spatial) (n : Direction) :
    ⟪(n : Spatial), spatialCross q n⟫ = 0 := by
  rw [inner_dot, spatialCross, WithLp.ofLp_toLp, dot_cross_self]

namespace Polarization

variable (P : Polarization)

def magnetic (r : ℝ) (n : Direction) (q : Spatial) : Photon :=
  WithLp.toLp 2 fun i => √(r/2) * ⟪spatialCross q n, P.basis n i.succ⟫

theorem magnetic_curl (r : ℝ) (n : Direction) (q : Spatial) (i : Fin 2) :
    P.magnetic r n q i =
      √(r/2) * ⟪q, spatialCross n (P.basis n i.succ)⟫ := by
  change √(r/2) * ⟪spatialCross q n, P.basis n i.succ⟫ = _
  rw [real_inner_comm, inner_dot, inner_dot, spatialCross, spatialCross,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp, triple_product_permutation]

/-- The full bilinear transverse covariance, before choosing a test polarization. -/
theorem magnetic_gram {r : ℝ} (hr : 0 < r) (n : Direction) (q p : Spatial) :
    ⟪P.magnetic r n q, P.magnetic r n p⟫ =
      r/2 * (⟪q,p⟫ - ⟪q,(n : Spatial)⟫ * ⟪(n : Spatial),p⟫) := by
  have h := (P.basis n).sum_inner_mul_inner (spatialCross q n) (spatialCross p n)
  rw [Fin.sum_univ_succ, P.normal, curl_perp, mul_zero, zero_add, transverse_curl_gram] at h
  rw [← h, PiLp.inner_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [RCLike.inner_apply, conj_trivial]
  change (√(r/2) * ⟪spatialCross p n, P.basis n i.succ⟫) *
    (√(r/2) * ⟪spatialCross q n, P.basis n i.succ⟫) = _
  rw [real_inner_comm (P.basis n i.succ) (spatialCross p n)]
  rw [mul_mul_mul_comm, ← sq, sq_sqrt (by positivity)]
  ring

theorem magnetic_weight {r : ℝ} (hr : 0 < r) (n : Direction) (q : Spatial) :
    ‖P.magnetic r n q‖ ^ 2 = neutralMagneticWeight r n q := by
  rw [← real_inner_self_eq_norm_sq, P.magnetic_gram hr, real_inner_self_eq_norm_sq,
    real_inner_comm q (n : Spatial), neutralMagneticWeight, sq ⟪q,(n : Spatial)⟫]

end Polarization

/-- The one-photon restriction of dΓ(ω) is the scalar ω at fixed momentum. -/
def freeGenerator (v : Spatial) (r : ℝ) (n : Direction) (ψ : Photon) : Photon :=
  (r*doppler v n) • ψ

def freeHeat (v : Spatial) (r : ℝ) (n : Direction) (ψ : Photon) (τ : ℝ) : Photon :=
  exp (-(τ*(r*doppler v n))) • ψ

theorem free_equation (v : Spatial) (r : ℝ) (n : Direction) (ψ : Photon) (τ : ℝ) :
    freeHeat v r n ψ 0 = ψ ∧
      HasDerivAt (freeHeat v r n ψ) (-(freeGenerator v r n (freeHeat v r n ψ τ))) τ := by
  refine ⟨by simp [freeHeat], ?_⟩
  convert (((hasDerivAt_id' τ).mul_const (r*doppler v n)).neg.exp.smul_const ψ) using 1
  simp only [freeHeat, freeGenerator, Pi.neg_apply]
  module

theorem free_lab_energy (v : Spatial) (r : ℝ) (n : Direction) :
    r * doppler v n + ⟪v, r • (n : Spatial)⟫ = r := by
  rw [real_inner_smul_right, doppler]
  ring

namespace Polarization

variable (P : Polarization)

theorem free_covariance (v : Spatial) {r : ℝ} (hr : 0 < r) (n : Direction)
    (q p : Spatial) (τ : ℝ) :
    ⟪P.magnetic r n q, freeHeat v r n (P.magnetic r n p) τ⟫ =
      exp (-(τ*(r*doppler v n))) *
        (r/2 * (⟪q,p⟫ - ⟪q,(n : Spatial)⟫ * ⟪(n : Spatial),p⟫)) := by
  rw [freeHeat, real_inner_smul_right, P.magnetic_gram hr]

/-- The magnetic one-photon measure in moving coordinates and its pushforward
to positive laboratory energy. -/
theorem neutral_atom {v : Spatial} (hv : ‖v‖ < 1) {r : ℝ} (hr : 0 < r) (n : Direction)
    {q : Spatial} (hq : q ≠ 0) (hperp : ⟪q,(n : Spatial)⟫ = 0) :
    let ψ := P.magnetic r n q
    let ω := r*doppler v n
    let μ := ENNReal.ofReal (‖ψ‖^2) • Measure.dirac ω
    0 < ω ∧ 0 < μ {ω} ∧
      μ.map (fun y => y + ⟪v, r • (n : Spatial)⟫) =
        ENNReal.ofReal (‖ψ‖^2) • Measure.dirac r ∧
      ∀ τ, laplaceTransform μ τ = ENNReal.ofReal ⟪ψ, freeHeat v r n ψ τ⟫ := by
  intro ψ ω μ
  obtain ⟨hω, hp, _⟩ := neutralPhoton_atom hr n hv hq hperp 0
  refine ⟨hω, ?_, ?_, ?_⟩
  · unfold μ ψ
    rw [P.magnetic_weight hr]
    exact hp
  · unfold μ ω
    rw [Measure.map_smul, Measure.map_dirac (by fun_prop), free_lab_energy]
  · intro τ
    rw [freeHeat, real_inner_smul_right, real_inner_self_eq_norm_sq, mul_comm (exp _)]
    unfold μ ψ
    rw [P.magnetic_weight hr]
    exact (neutralPhoton_atom hr n hv hq hperp τ).2.2

/-- Arbitrarily soft positive-energy modes with nonzero magnetic spectral weight
exist in each unit direction, simultaneously in the moving and laboratory frames. -/
theorem soft_photon {v : Spatial} (hv : ‖v‖ < 1) (n : Direction)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, ∃ q : Direction, 0 < r ∧ r < ε ∧ 0 < r*doppler v n ∧
      r*doppler v n < ε ∧ 0 < ‖P.magnetic r n q‖ ^ 2 := by
  let q : Direction := ⟨P.basis n 1, (P.basis n).orthonormal.1 1⟩
  have hq : (q : Spatial) ≠ 0 := norm_ne_zero_iff.mp (by rw [q.2]; norm_num)
  have hperp : ⟪(q : Spatial), (n : Spatial)⟫ = 0 := by
    change ⟪P.basis n 1, (n : Spatial)⟫ = 0
    rw [← P.normal n]
    exact (P.basis n).orthonormal.2 (by decide : (1 : Fin 3) ≠ 0)
  have hr : 0 < ε/2 := by positivity
  refine ⟨ε/2, q, hr, by linarith, mul_pos hr (doppler_pos hv n), ?_, ?_⟩
  · nlinarith [(doppler_bounds v n).2]
  · rw [P.magnetic_weight hr]
    exact neutralMagneticWeight_pos hr n hq hperp

end Polarization
end UV.RigidFinish
