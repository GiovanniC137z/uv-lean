import UV.CriticalWilsonMixedNormShift
import UV.CriticalWilsonGradientRoom

/-! Differentiate the sum over windings in an actual input coordinate. The bound used for exchanging the sum may depend on the individual field. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.MixedNorm

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop
open UV.WilsonCharge ProbabilityTheory
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open UV.RelativeSoft.FlatPhoton
open scoped NNReal
local notation "V" => OSFourSpace
local notation "μ₄" => commonGaussian 4
open UV.RelativeSoft.Chord UV.CellSpectrum
variable {D : ChordFrame} (p : Point D) {σ : ℝ} (e : ℝ) (i : Fin 4)
variable {A : V → V} {U : ℝ} (x y : SpinPoint)

def axisDerivative (b : NormalReciprocalBasis) (σ e : ℝ) (A : V → V) (i : Fin 4)
    (x y : SpinPoint) :=
  ∑' w : NormalReciprocalLattice b, entrySlope σ e A x.1 ((w:V)+(y.1-x.1)) x.2 y.2 (osAxis i)

def shiftedEntry (b : NormalReciprocalBasis) (σ e : ℝ) (A : V → V) (i : Fin 4)
    (x y : SpinPoint) (t : ℝ) :=
  endpointSpin b σ e A x.1 (y.1+step i t) (x.2,y.2)

theorem shell_sum (b : NormalReciprocalBasis) (hs : 0 < σ) (h1 : σ≤1) (z : V) :
    Summable (fun w : NormalReciprocalLattice b => shell σ ((w:V)+z)) := by
  obtain ⟨C,_,c⟩ := coat_sup b
  have t := ENNReal.summable_toReal
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (c hs h1 z))
  simpa only [ENNReal.toReal_ofReal (shell_pos hs _).le] using t

theorem shifted_derivative (b : NormalReciprocalBasis) (hs : 0<σ) (h1 : σ≤1)
    (a : ShiftBound A U) :
    HasDerivAt (shiftedEntry b σ e A i x y) (axisDerivative b σ e A i x y) 0 := by
  let S := max σ⁻¹ (|e| * (2*U))
  let v := fun (w : NormalReciprocalLattice b) => (w:V)+(y.1-x.1)
  let f := fun w t => liftedEntry σ e A x.1 (v w+step i t) x.2 y.2
  let g := fun w t => entrySlope σ e A x.1 (v w+step i t) x.2 y.2 (osAxis i)
  have d (w) (t : ℝ) (_ : t ∈ Metric.ball (0:ℝ) σ) : HasDerivAt (f w) (g w t) t :=
    lift_deriv hs x.2 y.2 (osAxis i) a.smooth e x.1 (v w) t
  have m (w) (t : ℝ) (ht : t ∈ Metric.ball (0:ℝ) σ) :
      ‖g w t‖ ≤ slopePrice*S*shell σ (v w) := by
    apply slope_bound hs x.2 y.2 (bounded_gradient a hs h1) e (le_max_left ..) (le_max_right ..)
    rw [add_sub_cancel_left,step_norm]
    exact (show |t| < σ by simpa [Metric.mem_ball] using ht).le
  have u : Summable (fun w => f w 0) := by
    simpa only [f,v,step,zero_smul,add_zero] using
      (endpoint_entry_limit b hs e A x.1 y.1 x.2 y.2).summable
  have eq : shiftedEntry b σ e A i x y = fun t => ∑' w, f w t := by
    funext t
    rw [shiftedEntry,entry_sum b hs]
    apply tsum_congr
    intro w
    dsimp only [f,v]
    rw [show (w:V)+(y.1+step i t-x.1)=(w:V)+(y.1-x.1)+step i t by abel]
  rw [eq]
  have q := hasDerivAt_tsum_of_isPreconnected (g:=f) (g':=g)
    ((shell_sum b hs h1 (y.1-x.1)).mul_left (slopePrice*S))
    Metric.isOpen_ball (convex_ball (0:ℝ) σ).isPreconnected d m
    (Metric.mem_ball_self hs) u (Metric.mem_ball_self hs)
  simpa only [axisDerivative,g,v,step,zero_smul,add_zero] using q


end UV.CriticalWilson.MixedNorm
