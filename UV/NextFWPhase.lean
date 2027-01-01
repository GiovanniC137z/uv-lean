import UV.ContinuationSectorPlane
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Regular two-body coarea on the chosen sector plane with unequal
masses. The coefficient of dΩ uses the positive mass-shell density. -/
noncomputable section
namespace UV.SectorPlane.Elastic
open Real

def kallen (s a b : ℝ) := s^2+a^2+b^2-2*s*a-2*s*b-2*a*b
/-- Natural-unit shell magnitude for spatial radius p. -/
def energy (m p : ℝ) := sqrt (p^2+m^2)
def total (m M p : ℝ) := energy m p+energy M p

theorem energy_derivative (m : ℝ) {p : ℝ} (hp : 0<p) :
    HasDerivAt (energy m) (p/energy m p) p := by
  have h := ((hasDerivAt_pow 2 p).add_const (m^2)).sqrt (by positivity)
  convert h using 1
  unfold energy
  norm_num
  ring

theorem total_strict (m M : ℝ) :
    StrictMonoOn (total m M) (Set.Ici 0) := by
  intro p hp q _ h
  have lt := pow_lt_pow_left₀ h (show 0≤p from hp) (by decide : (2:ℕ)≠0)
  exact add_lt_add (sqrt_lt_sqrt (by positivity) (add_lt_add_right lt _))
    (sqrt_lt_sqrt (by positivity) (add_lt_add_right lt _))

/-- Invariant flux 4 sqrt((p·k)²−m²M²) with opposite spatial momenta. -/
def flux (m M p : ℝ) :=
  4*sqrt ((energy m p*energy M p + p^2)^2 - m^2*M^2)

/-- Positive shell coarea at the unique regular radial root. The two
one-particle factors and the four-dimensional conservation normalization
are explicit. -/
def phaseDensity (m M p : ℝ) :=
  ((2*π)^4*p^2)/(((2*π)^3*2*energy m p)*((2*π)^3*2*energy M p)) /
    |deriv (total m M) p|

def transfer (p c : ℝ) := -2*p^2*(1-c)

theorem phase_space (m M : ℝ) {p : ℝ} (hp : 0<p) (c w : ℝ) :
    let s := total m M p ^ 2
    let L := kallen s (m^2) (M^2)
    flux m M p = 2*sqrt L ∧ p = sqrt L / (2*sqrt s) ∧
    phaseDensity m M p = p/(16*π^2*sqrt s) ∧
    w/flux m M p * phaseDensity m M p * (2*π) / |deriv (transfer p) c| = w/(16*π*L) := by
  intro s L
  let x := energy m p
  let y := energy M p
  have hx : 0<x := by unfold x energy; positivity
  have hy : 0<y := by unfold y energy; positivity
  have a : m^2=x^2-p^2 := by unfold x energy; rw [sq_sqrt (by positivity)];ring
  have b : M^2=y^2-p^2 := by unfold y energy; rw [sq_sqrt (by positivity)];ring
  have hS : sqrt s=x+y := sqrt_sq (add_pos hx hy).le
  have hL : L=(2*p*(x+y))^2 := by
    change kallen ((x+y)^2) (m^2) (M^2) = _
    rw [a,b,kallen];ring
  have hF : flux m M p=2*sqrt L := by
    change 4*sqrt ((x*y + p^2)^2 - m^2*M^2)=_
    rw [a,b,show (x*y+p^2)^2-(x^2-p^2)*(y^2-p^2)=(p*(x+y))^2 by ring,hL,
      sqrt_sq (by positivity),sqrt_sq (by positivity)]
    ring
  have ht : deriv (total m M) p=p/x+p/y :=
    ((energy_derivative m hp).add (energy_derivative M hp)).deriv
  have hd : phaseDensity m M p = p/(16*π^2*sqrt s) := by
    rw [phaseDensity,ht,abs_of_pos (by positivity),hS]
    change (2*π)^4*p^2/(((2*π)^3*2*x)*((2*π)^3*2*y))/(p/x+p/y)=_
    field_simp
    ring
  refine ⟨hF,?_,hd,?_⟩
  · rw [hL,hS,sqrt_sq (by positivity)]
    field_simp
  · have dt : deriv (transfer p) c=2*p^2 := by
      unfold transfer
      exact Eq.trans (((hasDerivAt_id' c).const_sub 1).const_mul (-2*p^2)).deriv (by ring)
    rw [dt,abs_of_pos (by positivity),hF,hd,hL,hS,sqrt_sq (by positivity)]
    field_simp

end UV.SectorPlane.Elastic
