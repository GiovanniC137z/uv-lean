import UV.OpticalEndpointBundleIndex
import UV.OpticalEndpointCircleWeight

/-! All finite powers remain square integrable at every real determinant strength. Closure uses the same radial law in both factors. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary



def Affordable (f:M.Path→ℝ) : Prop :=
  Measurable f ∧ (∀ p,0≤f p) ∧ ∀ (n:ℕ) (A:ℝ),
    MemLp (fun p=>f p^n*exp (A*M.B p)) 2 M.law

namespace Affordable
variable {M} {f g:M.Path→ℝ}

theorem below (a:M.Affordable f) (m:Measurable g) (h:∀ p,g p∈Icc 0 (f p)) :
    M.Affordable g := by
  refine ⟨m,fun p=>(h p).1,fun n A=>?_⟩
  refine (a.2.2 n A).mono
    (((m.pow_const n).mul ((measurable_const (a:=A)).mul M.B_m).exp).aestronglyMeasurable) ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (h p).1 _) (exp_nonneg _)),
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg (a.2.1 p) _) (exp_nonneg _))]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h p).1 (h p).2 _) (exp_nonneg _)

theorem mul (a:M.Affordable f) (b:M.Affordable g) :
    M.Affordable (fun p=>f p*g p) := by
  have m:=a.1.mul b.1
  refine ⟨m,fun p=>mul_nonneg (a.2.1 p) (b.2.1 p),fun n A=>?_⟩
  apply (memLp_two_iff_integrable_sq
    (((m.pow_const n).mul ((measurable_const (a:=A)).mul M.B_m).exp).aestronglyMeasurable)).mpr
  apply ((a.2.2 (n*2) A).integrable_mul (b.2.2 (n*2) A)).congr
  filter_upwards with p
  simp only [Pi.mul_apply,pow_mul,mul_pow]
  ring

theorem add (a:M.Affordable f) (b:M.Affordable g) :
    M.Affordable (fun p=>f p+g p) := by
  have m:=a.1.add b.1
  refine ⟨m,fun p=>add_nonneg (a.2.1 p) (b.2.1 p),fun n A=>?_⟩
  have k:=((a.2.2 n A).add (b.2.2 n A)).const_mul ((2:ℝ)^n)
  refine k.mono (((m.pow_const n).mul ((measurable_const (a:=A)).mul M.B_m).exp).aestronglyMeasurable) ?_
  filter_upwards with p
  have u:=a.2.1 p
  have v:=b.2.1 p
  simp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),←add_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
  rcases le_total (f p) (g p) with e|e
  · refine (pow_le_pow_left₀ (add_nonneg u v) (show f p+g p≤2*g p by linarith) n).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  refine (pow_le_pow_left₀ (add_nonneg u v) (show f p+g p≤2*f p by linarith) n).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem pow (a:M.Affordable f) (k:ℕ) : M.Affordable (fun p=>f p^k) := by
  refine ⟨a.1.pow_const _,fun p=>pow_nonneg (a.2.1 p) _,fun n A=>?_⟩
  simpa only [pow_mul] using a.2.2 (k*n) A

end Affordable

end Model

end UV.OpticalMoment
