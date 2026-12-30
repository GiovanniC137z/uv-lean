import UV.LocalNormalSpectrumVariance
import UV.LocalNormalSpectrumContinuity
import UV.LocalNormalSpectrumReflection
import UV.LocalNormalNumber

/-! Pass from the compact packet to the existing local normal estimates. Positivity of the massive field and continuity of the translated frame are derived from their exact transforms. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal SchwartzMap Classical
namespace UV.LocalNormal.Spectrum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
open UV.MovingGauss UV.RootMagneticPhysicalFourier
local notation "S" => Spatial
local notation "R" => (Measure.restrict (volume : Measure ℝ) (Ioi 0))
variable {M t s : ℝ} {h : S → ℝ}

variable (H : Packet h) (m : 0 < M) (v : massive M h 0 0 = 1)

def frame : Frame (normal H m v) Space := ⟨state H m,state_cont H m,equal_time H m⟩

theorem packet_estimate (D : Region) (u : ℕ → Space) {N : ℝ}
    (e : HasSum (fun i => ‖u i‖^2) N) {r : S → ℝ}
    (l : ∀ x, HasSum (fun i => ‖⟪state H m x, u i⟫‖^2) (r x)) :
    Integrable r D.μ ∧ (∫ x, r x ∂D.μ) ≤ cost (normal H m v) * N :=
  (frame H m v).trace_estimate D u e l

theorem normal_covariance (D : Region) (w : Space) :
    (∫ x, ‖⟪state H m x,w⟫‖^2 ∂D.μ) ≤ cost (normal H m v) * ‖w‖^2 :=
  (frame H m v).bessel D w

include H m v in
theorem unit_variance : (∫ k, density M h k ∂mom) = 1 := (spectral_variance H m).symm.trans v

include H in
theorem normalized_field {x : S} (hx : h x ≠ 0) :
    ∃ (c : ℝ) (g : S → ℝ) (K : Packet g) (b : massive M g 0 0 = 1),
      0 < c ∧ (∀ y, g y = c*h y) ∧ (∫ k, density M g k ∂mom) = 1 ∧
      Nonempty (Frame (normal K m b) Space) := by
  obtain ⟨c,p,k,b⟩ := normalized H m hx
  exact ⟨c,_,k,b,p,fun _ => rfl,unit_variance k m b,⟨frame k m b⟩⟩

end UV.LocalNormal.Spectrum
