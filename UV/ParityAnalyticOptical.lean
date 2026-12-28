import UV.ParityAnalyticDeterminant
import UV.ParityAnalyticJump

/-! Optical inclusivity imposed on the actual upper-rim discontinuity.
The shell factor can have a null set of zeros. We derive the
density for the original covariance before using the optical
hypothesis. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

variable {n : ℕ} (G : Covariance n) {a : ℝ}
def absorptive (a S : ℝ) (z : ℂ) (y : ℝ) :=
  ‖z‖^2*(-(analyticResponse G a (rim (-S) y)).im/Real.pi)

def physicalCut (a S : ℝ) (z : ℂ) := limUnder (𝓝[>] (0:ℝ)) (absorptive G a S z)

theorem density_limit (hg : Holomorphic G) (ha : 0<a) :
    ∀ᵐ S ∂volume.restrict (Ioi (0:ℝ)),∀ z : ℂ,
      Tendsto (absorptive G a S z) (𝓝[>] 0) (𝓝 (G.cut S z)) := by
  filter_upwards [physical_jump G hg ha] with S hS
  intro z
  change Tendsto (fun y => absorptive G a S z y) _ _
  simp only [absorptive,analyticResponse,div_ofReal_im]
  have h := (((hS.div_const (2*Real.pi^2)).neg.div_const Real.pi).const_mul (‖z‖^2))
  have he : ‖z‖^2*(-(-Real.pi*parityPhaseCut G.phase S/(2*Real.pi^2))/Real.pi)=G.cut S z := by
    rw [Covariance.cut]
    field_simp
  rw [he] at h
  exact h

theorem density_ae (hg : Holomorphic G) (ha : 0<a) :
    ∀ᵐ S ∂volume.restrict (Ioi (0:ℝ)),∀ z : ℂ,physicalCut G a S z=G.cut S z := by
  filter_upwards [density_limit G hg ha] with S hS
  exact fun z => (hS z).limUnder_eq

variable {G} {m : ℝ} {r : ℕ}

def Inclusive (A : Atom G m r) (a : ℝ) (f : ℝ → ℂ) :=
  ∀ᵐ S ∂volume.restrict (Ioi (0:ℝ)),f S≠0 ∧
    (if 4*m^2<S then A.crossed S (f S) else 0) ≤ physicalCut G a S (f S)

theorem optical_of_physical (hg : Holomorphic G) (ha : 0<a)
    {A : Atom G m r} {f : ℝ → ℂ} (h : Inclusive A a f) : Optical A f := by
  filter_upwards [h,density_ae G hg ha] with S hS he
  rwa [←he]

end UV.ParityFinish
