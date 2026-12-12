import UV.CTTorusSewPhysical

/-! The measured exponential appearing in the open-line derivative is
the uncancelled pair of gauge phases of the entire straight-link word.
The same superposition of measured modes removes precisely the high
carrier frequency part of the temporal connection. -/
noncomputable section
open MeasureTheory Finset
open scoped ContDiff
namespace UV.SectorPlane.CTSew
variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MeasurableSpace Q] {v₀ : ℝ} (c : GradedGaugeCutoff v₀) (a : ℝ) (e : CTEnds Q P) (q : Q) (y : P)

def primitive (X : ThinCurrentPlane) := ∑ i, c.measuredMode a
    (e.frequency i q) (e.momentum i q) (e.amplitude i y) X

theorem smooth : ContDiff ℝ ∞ (primitive c a e q y) :=
  ContDiff.sum (fun _ _ => c.mode_smooth _ _ _ _)

theorem phase_endpoints : e.phase c a q y =
    Complex.exp (Complex.I*(((primitive c a e q y e.final - primitive c a e q y e.initial : ℝ):ℂ))) := by
  rw [CTEnds.phase_eq,primitive,primitive,Finset.sum_sub_distrib]

theorem link_word {B : WilsonConnection} (hc : Continuous B)
    (X : ℕ → ThinCurrentPlane) (n : ℕ) (hi : X 0=e.initial) (hf : X n=e.final) :
    let α := primitive c a e q y
    (∏ j ∈ range n,wilsonLinkPhase (fun w => B w+fderiv ℝ α w) (X j) (X (j+1)-X j)) =
      e.phase c a q y * ∏ j ∈ range n,wilsonLinkPhase B (X j) (X (j+1)-X j) := by
  intro α
  have ht := (smooth c a e q y).of_le (show (1:WithTop ℕ∞) ≤ ∞ by norm_num)
  have shift (j : ℕ) :
      wilsonLineIntegral (fun w => B w + fderiv ℝ α w) (X j) (X (j+1)-X j) =
      wilsonLineIntegral B (X j) (X (j+1)-X j) + (α (X (j+1))-α (X j)) := by
    rw [wilson_line_gauge_shift hc ht,add_sub_cancel]
  simp only [wilsonLinkPhase,← Complex.exp_sum,← Finset.mul_sum,← Complex.ofReal_sum,shift,
    sum_add_distrib,sum_range_sub (fun j => α (X j)),hi,hf,phase_endpoints,← Complex.exp_add]
  simp only [Complex.ofReal_add,mul_add,add_comm]
  rfl

def potential (X : ThinCurrentPlane) (i : Fin e.count) :=
  Real.exp (-(a*‖e.momentum i q‖))*
    (e.amplitude i y * thinPlaneWave (thinSpatialPoint (e.frequency i q) (e.momentum i q)) X).re

def high (X : ThinCurrentPlane) :=
  ∑ i,c.theta (e.frequency i q) * potential a e q y X i

def low (X : ThinCurrentPlane) :=
  ∑ i,(1-c.theta (e.frequency i q)) * potential a e q y X i

theorem remove_high (X : ThinCurrentPlane) :
    (∑ i,potential a e q y X i)-high c a e q y X=low c a e q y X := by
  simp only [low,high,sub_mul,one_mul,sum_sub_distrib]

theorem carrier_deriv (hv : 0<v₀) (X : ThinCurrentPlane) (s : ℝ) :
    let Y := fun t : ℝ => X+t • thinSpatialPoint 1 0
    HasDerivAt (fun t => primitive c a e q y (Y t)) (high c a e q y (Y s)) s := by
  intro Y
  unfold primitive high
  apply HasDerivAt.fun_sum
  intro i _
  simpa only [potential,Y,mul_assoc] using
    c.mode_carrier hv a (e.frequency i q) (e.momentum i q) (e.amplitude i y) X s

theorem conjugacy {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (hv : 0<v₀) (X : ThinCurrentPlane) {s : ℝ} {ψ : ℝ → D} {ψ' : D} (hd : HasDerivAt ψ ψ' s) :
    let Y := fun t : ℝ => X+t • thinSpatialPoint 1 0
    let U := fun t => Complex.exp (-Complex.I*(primitive c a e q y (Y t):ℂ))
    deriv (fun t => U t • ψ t) s +
      (Complex.I*((∑ i,potential a e q y (Y s) i:ℝ):ℂ)) • (U s • ψ s) =
      U s • (ψ' + (Complex.I*(low c a e q y (Y s):ℂ)) • ψ s) := by
  intro Y U
  rw [←remove_high]
  exact graded_carrier_gauge_conjugacy (carrier_deriv c a e q y hv X s) hd

end UV.SectorPlane.CTSew
