import UV.NormalModeSignal
import UV.NormalWhiteLinear

/-! One real Gaussian family for all probe directions and all normal locations at a fixed nonzero momentum. Normal Fourier inversion fixes the full unaveraged covariance. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.NormalCovariance
open UV.SectorPlane UV.NormalPrecision UV.RootMagneticPhysicalFourier UV.RevisionSpectrum
variable {d : ℕ} {z L : ℝ}


open UV.SlabPhoton UV.SlabPhoton.Vacuum UV.OpticalMoment.SlabOrder

theorem basis (d : ℕ) : ∃ I : Type,Countable I ∧ Nonempty (HilbertBasis I ℝ (Signals d)) := by
  obtain ⟨S,b,_⟩ := exists_hilbertBasis ℝ (Signals d)
  letI : Fact ((2:ENNReal)≠⊤) := ⟨by norm_num⟩
  letI : IsSeparable (physicalMomentumMeasure (Normal d)) := isSeparable_of_sigmaFinite _
  exact ⟨S,real_basis_countable b,⟨b⟩⟩

variable {I : Type} (b : HilbertBasis I ℝ (Signals d)) {p : OSFourSpace}
theorem sqpos (hp : p ≠ 0) : 0<‖p‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hp)

def Z (hp : p≠0) (r : Normal d) (u : OSFourSpace) :=
  realise b (amplitude (sqpos hp) p r u)
def U (hp : p≠0) (r : Fin d → ℝ) (u : OSFourSpace) :=
  weight (‖p‖^2) d • Z b hp (WithLp.toLp 2 r) u

theorem observed_eq (hp : p≠0) (r : Fin d → ℝ) (u : OSFourSpace) :
    U b hp r u=realise b (observed (sqpos hp) p (WithLp.toLp 2 r) u) := by
  rw [observed,map_smul]
  rfl

theorem unscaled (hp : p≠0) (r s : Normal d) (u v : OSFourSpace) :
    ((∫ ω,Z b hp r u ω*Z b hp s v ω ∂white I:ℝ):ℂ)=
      ↑⟪u,projected p v⟫*(∫ k,wave (‖p‖^2) (r-s) k ∂physicalMomentumMeasure (Normal d)) := by
  rw [Z,Z,second,gram,inverses (sqpos hp),Complex.ofReal_mul]

theorem full (hp : p≠0) (r s : Fin d → ℝ) (u v : OSFourSpace) :
    ⟪U b hp r u,U b hp s v⟫ =
      ⟪u,projected p v⟫/(2*‖p‖^2) * exp (-‖p‖^2*∑ i,|r i-s i|) := by
  rw [observed_eq,observed_eq,LinearIsometry.inner_map_map,observed_gram]
  rfl

theorem expectation (hp : p≠0) (r s : Fin d → ℝ) (u v : UnitVector OSFourSpace) :
    (∫ ω,U b hp r u.val ω*U b hp s v.val ω ∂white I)=
      wilsonTransverseEntry u v p/(2*‖p‖^2)*exp (-‖p‖^2*∑ i,|r i-s i|) := by
  rw [observed_eq,observed_eq,second,observed_gram]
  rfl

theorem gaussian [Countable I] {J : Type} (hp : p≠0) (s : Finset J) (u : J → OSFourSpace)
    (r : J → Fin d → ℝ) (c : J → ℝ) (a : ℝ) :
    (∫ ω,character (a*(∑ j ∈ s,c j • U b hp (r j) (u j)) ω) ∂white I)=
      Complex.exp ((-(a^2*‖∑ j ∈ s,c j • observed (sqpos hp) p
        (WithLp.toLp 2 (r j)) (u j)‖^2)/2:ℝ):ℂ) := by
  simp_rw [observed_eq]
  exact joint b s (fun j => observed (sqpos hp) p (WithLp.toLp 2 (r j)) (u j)) c a

end UV.NormalCovariance
