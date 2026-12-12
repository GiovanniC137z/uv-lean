import UV.SeamResummedPhysicalSlab
import Mathlib.Probability.Distributions.Gaussian.Real

/-! All hopping orders for the two active slots. Every vertex applies
the exchange σ₁ with a factor g. The chamber includes no projection
onto odd lengths. That selection follows from the endpoint vectors.
The fixed-mark Gaussian is the single joint current readout and
retains interference between different hop times. -/
noncomputable section
namespace UV.SeamResummed
open MeasureTheory Set Filter Real ProbabilityTheory UV.MarkedRoot.OrderedAction
open scoped Topology NNReal

def selectionGaussian {Ω E : Type*} [NormedAddCommGroup E] {h : ℕ}
    (J : Fin h→Ω→E) (B : Ω→ℝ) (e : ℝ) (ω : Ω) : ℝ :=
  ((exp (-(e^2*B ω)):ℂ)*charFun (gaussianReal 0 (‖∑ i,J i ω‖^2).toNNReal) e).re

theorem selection_gaussian_value {Ω E : Type*} [NormedAddCommGroup E] {h : ℕ}
    (J : Fin h→Ω→E) (B : Ω→ℝ) (e : ℝ) (ω : Ω) :
    selectionGaussian J B e ω = exp (-(e^2*(halfEnergy (fun p => ∑ i,J i p) ω+B ω))) := by
  have cf : charFun (gaussianReal 0 (‖∑ i,J i ω‖^2).toNNReal) e =
      (exp (-(e^2*halfEnergy (fun p => ∑ i,J i p) ω)):ℂ) := by
    rw [charFun_gaussianReal,Complex.ofReal_exp]
    congr 1
    unfold halfEnergy
    push_cast
    rw [Real.coe_toNNReal _ (by positivity)]
    push_cast
    ring
  rw [selectionGaussian,cf,←Complex.ofReal_mul,Complex.ofReal_re,←exp_add]
  congr 1
  ring

theorem selection_gaussian_transfer {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {h : ℕ}
    (μ : Measure Ω) (J : Fin h→Ω→E) (B : Ω→ℝ) (nn : ∀ ω,0≤B ω)
    (m : Measurable (fun ω => (halfEnergy (fun p => ∑ i,J i p) ω+B ω).toNNReal))
    {ν : Measure ℝ≥0} (law : μ.map (fun ω => (halfEnergy (fun p => ∑ i,J i p) ω+B ω).toNNReal) = ν)
    (e : ℝ) :
    (∫ ω,selectionGaussian J B e ω ∂μ) = costTransform (e^2) ν := by
  rw [costTransform,←law,integral_map m.aemeasurable (by fun_prop)]
  apply integral_congr_ae
  apply ae_of_all
  intro ω
  have np : 0 ≤ halfEnergy (fun p => ∑ i,J i p) ω+B ω := add_nonneg
    (div_nonneg (sq_nonneg _) (by norm_num)) (nn ω)
  simp only [selection_gaussian_value,Real.coe_toNNReal _ np]

def selectionFlip (v : ℝ×ℝ) := (v.2,v.1)
def selectionSlotReadout (h : ℕ) := (selectionFlip^[h] (1,0)).2

theorem selection_slot_parity (n : ℕ) :
    selectionSlotReadout (2*n)=0 ∧ selectionSlotReadout (2*n+1)=1 := by
  have even : selectionFlip^[2*n] (1,0)=(1,0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ,Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      rfl
  unfold selectionSlotReadout
  rw [Function.iterate_succ_apply',even]
  exact ⟨rfl,rfl⟩

/-- Signed Dyson term with the transfer from active slot one to two.
The sign correction is applied also for g < 0. -/
def selectionDysonTerm (g T u : ℝ) {h : ℕ} (K : TimeCostKernel h) :=
  sign g * g^h * ∫ s in (fun t : Fin h → ℝ => T • t) '' directionalOrderedSet h,
    selectionSlotReadout h * costTransform u (K s)

def selectionDyson (g T M Ms : ℝ) (K : ∀ h:ℕ, TimeCostKernel h) (u : ℝ) :=
  exp (-(T*(M+Ms))) * ∑' h,selectionDysonTerm g T u (K h)

private theorem signed_odd_power (g : ℝ) (n : ℕ) : sign g * g^(2*n+1) = |g|^(2*n+1) := by
  rcases lt_trichotomy g 0 with hg|hg|hg
  · rw [Real.sign_of_neg hg,abs_of_neg hg,pow_succ,pow_succ,pow_mul,pow_mul,neg_sq]
    ring
  · simp [hg]
  rw [Real.sign_of_pos hg,abs_of_pos hg,one_mul]

theorem selection_dyson_terms (g T u : ℝ) (K : ∀ h:ℕ, TimeCostKernel h) (n : ℕ) :
    selectionDysonTerm g T u (K (2*n)) = 0 ∧
    selectionDysonTerm g T u (K (2*n+1)) = orderedHopTerm g T u (K (2*n+1)) := by
  simp only [selectionDysonTerm,(selection_slot_parity n).1,(selection_slot_parity n).2,
    zero_mul,integral_zero,mul_zero,one_mul,signed_odd_power,orderedHopTerm,and_self]

theorem selection_dyson_summable (g : ℝ) {T u : ℝ} (hT : 0<T) (hu : 0≤u)
    (K : ∀ h:ℕ,TimeCostKernel h) [∀ h, IsMarkovKernel (K h)] :
    Summable (fun h => ‖selectionDysonTerm g T u (K h)‖) := by
  apply Summable.even_add_odd
  · simp only [fun n => (selection_dyson_terms g T u K n).1,norm_zero,summable_zero]
  · simp only [fun n => (selection_dyson_terms g T u K n).2]
    exact ordered_series_summable hT hu g (fun n => K (2*n+1))

/-- The full sum in the active exchange channel is exactly the positive
odd-hop slab amplitude, including its mass factor. -/
theorem selection_dyson_eq (g M Ms : ℝ) {T : ℝ} (hT : 0<T) (K : ∀ h:ℕ,TimeCostKernel h)
    [∀ h, IsMarkovKernel (K h)] :
    EqOn (selectionDyson g T M Ms K) (fun u => slabAmplitude g T (T*(M+Ms)) u (fun n => K (2*n+1))) (Ici 0) := by
  intro u hu
  have even : Summable (fun n => selectionDysonTerm g T u (K (2*n))) := by
    simp only [fun n => (selection_dyson_terms g T u K n).1,summable_zero]
  have odd : Summable (fun n => selectionDysonTerm g T u (K (2*n+1))) := by
    simp only [fun n => (selection_dyson_terms g T u K n).2]
    exact (ordered_series_summable hT hu g (fun n => K (2*n+1))).of_norm
  rw [selectionDyson,←tsum_even_add_odd (f:=fun h => selectionDysonTerm g T u (K h)) even odd]
  simp only [fun n => (selection_dyson_terms g T u K n).1,fun n => (selection_dyson_terms g T u K n).2,
    tsum_zero,zero_add,slabAmplitude]

end UV.SeamResummed
