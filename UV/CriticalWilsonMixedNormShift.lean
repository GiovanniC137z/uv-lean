import UV.CriticalWilsonMixedNormVector
import UV.CriticalWilsonEndpoint

/-! Smooth deterministic shifts have a common cost from their value and first derivative bounds. No random higher derivative enters this estimate. -/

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
variable {σ U W : ℝ} {A G : V → V} (u : UnitVector V) (x z : V)

structure ShiftBound (A : V → V) (U : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ A
  value : ∀ x, ‖A x‖ ≤ U
  slope : ∀ x, ‖fderiv ℝ A x‖ ≤ U

theorem ShiftBound.nn (a : ShiftBound A U) : 0 ≤ U := (norm_nonneg _).trans (a.value 0)

theorem ShiftBound.zero : ShiftBound (fun _ => 0) 0 :=
  ⟨contDiff_const,fun _ => by simp,fun _ => by simp⟩

theorem ShiftBound.add (a : ShiftBound A U) (b : ShiftBound G W) :
    ShiftBound (A+G) (U+W) := by
  refine ⟨a.smooth.add b.smooth,fun x =>
    (norm_add_le ..).trans (add_le_add (a.value x) (b.value x)),fun x => ?_⟩
  rw [fderiv_add (a.smooth.differentiable (by simp) x) (b.smooth.differentiable (by simp) x)]
  exact (norm_add_le ..).trans (add_le_add (a.slope x) (b.slope x))

def probe (A : V → V) (u : UnitVector V) (x z : V) (t : ℝ) :=
  inner ℝ u.val (A (x+t • z)) + t*inner ℝ z (fderiv ℝ A (x+t • z) u.val)

theorem probe_cont (a : ContDiff ℝ ∞ A) : Continuous (probe A u x z) := by
  have b := a.continuous_fderiv (by simp)
  have c := a.continuous
  unfold probe
  fun_prop

theorem slope_add (a : ContDiff ℝ ∞ A) (g : ContDiff ℝ ∞ G) :
    slopeChord (A+G) x z u = slopeChord A x z u + slopeChord G x z u := by
  rw [show slopeChord A x z u = ∫ t in (0:ℝ)..1, probe A u x z t from rfl,
    show slopeChord G x z u = ∫ t in (0:ℝ)..1, probe G u x z t from rfl,
    ←intervalIntegral.integral_add ((probe_cont u x z a).intervalIntegrable _ _)
      ((probe_cont u x z g).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [probe,Pi.add_apply,fderiv_add (a.differentiable (by simp) _)
    (g.differentiable (by simp) _),ContinuousLinearMap.add_apply,inner_add_right]
  ring

theorem bounded_slope (a : ShiftBound A U) :
    |slopeChord A x z u| ≤ U+‖z‖*U := by
  have b (t : ℝ) (ht : t ∈ uIoc (0:ℝ) 1) : ‖probe A u x z t‖ ≤ U+‖z‖*U := by
    rw [uIoc_of_le zero_le_one] at ht
    unfold probe
    apply (norm_add_le ..).trans
    apply add_le_add
    · apply (norm_inner_le_norm _ _).trans
      rw [u.property,one_mul]
      exact a.value _
    rw [norm_mul,Real.norm_of_nonneg ht.1.le]
    apply (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans
    apply (norm_inner_le_norm _ _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply ((fderiv ℝ A _).le_opNorm _).trans
    rw [u.property,mul_one]
    exact a.slope _
  simpa only [slopeChord,probe,Real.norm_eq_abs,sub_zero,abs_one,mul_one,one_mul] using
    intervalIntegral.norm_integral_le_of_norm_le_const (f:=probe A u x z) b

theorem norm_le_grow (hs : 0<σ) (h1 : σ≤1) : ‖z‖ ≤ grow σ z := by
  have l : ‖z‖ ≤ ‖z‖/σ := by
    rw [le_div_iff₀ hs]
    exact mul_le_of_le_one_right (norm_nonneg _) h1
  unfold grow
  nlinarith only [l,sq_nonneg (‖z‖/σ-1)]

theorem bounded_gradient (a : ShiftBound A U) (hs : 0<σ) (h1 : σ≤1) :
    Gradient σ A (2*U) := by
  intro x z i
  apply (bounded_slope (osAxis i) x z a).trans
  change _ ≤ 2*U*grow σ z
  nlinarith only [mul_le_mul_of_nonneg_right (norm_le_grow z hs h1) a.nn,
    mul_le_mul_of_nonneg_right (grow_one σ z) a.nn]


end UV.CriticalWilson.MixedNorm
