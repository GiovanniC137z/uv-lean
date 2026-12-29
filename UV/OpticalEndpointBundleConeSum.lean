import UV.OpticalEndpointBundleCone

/-! Finite sums of reflected kernels with separate measurable bounds for each half. -/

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
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open Magnetic
variable {F G:M.History→ℂ} {f:M.half.History→ℂ} {A:M.half.History→ℝ}

def halfPrice (F:M.History→ℂ) (A:M.half.History→ℝ) :=
  Measurable A ∧ (∀ x,0≤A x) ∧ ∀ q, ‖F q‖≤A (M.segment false q)*A (M.segment true q)

theorem test_bound (p:M.halfPrice F A) {N:ℝ} (b:∀ x,‖f x‖*A x≤N) (q:M.History) :
    ‖M.tested f F q‖≤N^2 := by
  let x:=M.segment false q
  let y:=M.segment true q
  have a:=mul_nonneg (norm_nonneg (f x)) (p.2.1 x)
  have c:=mul_nonneg (norm_nonneg (f y)) (p.2.1 y)
  rw [tested,reflected,norm_mul,norm_mul,Complex.norm_conj,sq]
  apply (mul_le_mul_of_nonneg_left (p.2.2 q) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
  rw [mul_mul_mul_comm]
  exact mul_le_mul (b x) (b y) c (a.trans (b x))

theorem refl_sum {I:Type} (s:Finset I) (U:I→M.History→ℂ) (c:I→M.half.History→ℝ)
    (h:∀ i∈s,M.reflGood (U i)) (a:∀ i∈s,M.halfPrice (U i) (c i)) :
    M.reflGood (fun q=>∑ i∈s,U i q) := by
  apply M.refl_local (A:=fun x=>∑ i∈s,c i x)
    (Finset.measurable_sum _ (fun i u=>(h i u).1))
    (Finset.measurable_sum _ (fun i u=>(a i u).1))
  intro g m N b
  have t (i:I) (u:i∈s):Integrable (M.tested g (U i)) M.geometry:=by
    apply Integrable.of_bound (M.tested_m m (h i u).1).aestronglyMeasurable (N^2)
    apply ae_of_all
    apply M.test_bound (a i u)
    intro x
    exact (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f:=fun j=>c j x) (fun j v=>(a j v).2.1 x) u)
      (norm_nonneg _)).trans (b x)
  have y:M.tested g (fun q=>∑ i∈s,U i q)=(fun q=>∑ i∈s,M.tested g (U i) q):=by
    funext q
    simp only [tested,Finset.mul_sum]
  rw [y,integral_finset_sum _ t]
  exact positive_sum _ _ fun i u=>(h i u).2 g m (t i u)

theorem refl_pure_sum {I:Type} [Fintype I] (G:I→M.half.History→ℂ) (m:∀ i,Measurable (G i)) :
    M.reflGood (fun q=>∑ i,M.reflected (G i) q) := by
  apply M.refl_sum _ (fun i=>M.reflected (G i)) (fun i x=>‖G i x‖) (fun i _=>M.refl_pure (m i))
  exact fun i _=>⟨(m i).norm,fun x=>norm_nonneg _,fun q=>by
    simp only [reflected,norm_mul,Complex.norm_conj,le_refl]⟩

end Model

end UV.OpticalMoment
