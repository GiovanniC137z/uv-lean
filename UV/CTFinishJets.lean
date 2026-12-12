import UV.ContinueOrderedCurrentRootGraph
import UV.MatrixJacobi

/-! All mixed source derivatives of a finite matrix determinant with
a distinguished hopping variation. The expansion keeps the multiplication
order, the contact terms and the derivative of the hopping at the root.
Only invertibility at the evaluation point is required. -/

noncomputable section

open Filter Matrix
open scoped Matrix.Norms.L2Operator Topology ContDiff

namespace UV.SectorPlane

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ordered real source derivatives, last direction applied first. -/
def ctJet : List P → (P → E) → P → E
  | [], f, x => f x
  | v::vs, f, x => deriv (fun t : ℝ => ctJet vs f (x+t • v)) 0

private theorem ct_smooth_line {f : P → E} (hf : ContDiff ℝ ∞ f) (x v : P) :
    HasDerivAt (fun t : ℝ => f (x+t • v)) (fderiv ℝ f x v) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  simpa only [Function.comp_def, zero_smul, add_zero] using
    ((hf.differentiable (by simp) (x+(0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hl)

theorem ctJet_smooth {f : P → E} (hf : ContDiff ℝ ∞ f) (vs : List P) :
    ContDiff ℝ ∞ (ctJet vs f) := by
  induction vs with
  | nil => exact hf
  | cons v vs ih =>
    have he : ctJet (v::vs) f = fun x => fderiv ℝ (ctJet vs f) x v :=
      funext fun x => (ct_smooth_line ih x v).deriv
    rw [he]
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

private theorem ct_line {f : P → E} (hf : ContDiff ℝ ∞ f) (vs : List P) (x v : P) :
    HasDerivAt (fun t : ℝ => ctJet vs f (x+t • v)) (ctJet (v::vs) f x) 0 := by
  have h := ct_smooth_line (ctJet_smooth hf vs) x v
  rw [ctJet,h.deriv]
  exact h

/-- Each insertion contains a positive-order mark. The final factor
always contains one undivided hopping or one of its derivatives. -/
inductive CTVariation (P : Type*) where
  | root (vs : List P)
  | insert (v : P) (vs : List P) (tail : CTVariation P)
  | add (a b : CTVariation P)
  | neg (a : CTVariation P)

def CTVariation.diff (u : P) : CTVariation P → CTVariation P
  | .root vs => .add (.neg (.insert u [] (.root vs))) (.root (u::vs))
  | .insert v vs a => .add (.neg (.insert u [] (.insert v vs a)))
      (.add (.insert u (v::vs) a) (.insert v vs (a.diff u)))
  | .add a b => .add (a.diff u) (b.diff u)
  | .neg a => .neg (a.diff u)

def CTVariation.mixed : List P → CTVariation P
  | [] => .root []
  | u::us => (mixed us).diff u

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

def CTVariation.eval (D T : P → Mat) (x : P) : CTVariation P → Mat
  | .root vs => (D x)⁻¹ * ctJet vs T x
  | .insert v vs a => (D x)⁻¹ * ctJet (v::vs) D x * a.eval D T x
  | .add a b => a.eval D T x + b.eval D T x
  | .neg a => -a.eval D T x

variable {D T : P → Matrix ι ι ℂ}

private theorem ct_inverse_line (hD : ContDiff ℝ ∞ D) {x : P} (hu : IsUnit (D x)) (v : P) :
    HasDerivAt (fun t : ℝ => (D (x+t • v))⁻¹)
      (-((D x)⁻¹ * ctJet [v] D x * (D x)⁻¹)) 0 := by
  have hInv : HasFDerivAt Ring.inverse _ (D x) := hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit
  have hl : HasDerivAt (fun t : ℝ => D (x+t • v)) (ctJet [v] D x) 0 := ct_line hD [] x v
  have hi := hInv
  have hx : D x = D (x+(0:ℝ) • v) := by simp
  conv at hi => arg 3; rw [hx]

  simpa [Function.comp_def,Matrix.nonsing_inv_eq_ringInverse,←Ring.inverse_unit hu.unit,
    hu.unit_spec,mul_assoc] using hi.comp_hasDerivAt 0 hl

theorem CTVariation.derivative (w : CTVariation P)
    (hD : ContDiff ℝ ∞ D) (hT : ContDiff ℝ ∞ T) {x : P} (hu : IsUnit (D x)) (u : P) :
    HasDerivAt (fun t : ℝ => w.eval D T (x+t • u)) ((w.diff u).eval D T x) 0 := by
  have hi := ct_inverse_line hD hu u
  induction w with
  | add a b ha hb => exact ha.add hb
  | neg a ha => exact ha.neg
  | root vs =>
    simpa only [diff,eval,Pi.mul_apply,zero_smul,add_zero,neg_mul,mul_assoc] using
      hi.mul (ct_line hT vs x u)
  | insert v vs a ha =>
    simpa only [diff,eval,Pi.mul_apply,zero_smul,add_zero,neg_mul,mul_assoc,add_mul,add_assoc] using
      (hi.mul (ct_line hD (v::vs) x u)).mul ha

/-- The hopping-direction logarithmic derivative. Using the quotient
avoids any branch choice for the complex logarithm. -/
def ctJacobi (D T : P → Mat) (x : P) : ℂ :=
  deriv (fun z : ℂ => (D x + z • T x).det) 0 / (D x).det

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem ctJacobi_trace (D T : P → Mat) (x : P) :
    ctJacobi D T x = ((D x)⁻¹ * T x).trace := by
  rw [ctJacobi, UV.matrix_pencil_parameter_deriv, Matrix.inv_def]
  simp only [smul_mul_assoc,Matrix.trace_smul,smul_eq_mul,Ring.inverse_eq_inv]
  ring

theorem ctJacobi_mixed (hD : ContDiff ℝ ∞ D) (hT : ContDiff ℝ ∞ T)
    (us : List P) {x : P} (hu : IsUnit (D x)) :
    ctJet us (ctJacobi D T) x = ((CTVariation.mixed us).eval D T x).trace := by
  induction us generalizing x with
  | nil => exact ctJacobi_trace D T x
  | cons u us ih =>
    let tr := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap
    have hd := (CTVariation.mixed us).derivative hD hT hu u
    have h := tr.hasFDerivAt.comp_hasDerivAt 0 hd
    have hc : Continuous (fun t : ℝ => D (x+t • u)) := hD.continuous.comp (by fun_prop)
    have h0 : IsUnit (D (x+(0:ℝ) • u)) := by simpa only [zero_smul,add_zero] using hu
    have hU : ∀ᶠ t : ℝ in 𝓝 0, IsUnit (D (x+t • u)) := hc.continuousAt (Units.isOpen.mem_nhds h0)
    change deriv (fun t : ℝ => ctJet us (ctJacobi D T) (x+t • u)) 0 = _
    exact (h.congr_of_eventuallyEq (hU.mono fun _ ht => ih ht)).deriv

end UV.SectorPlane
