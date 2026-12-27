import UV.ZeroMassiveRate
import UV.HeatLinkOpenSource

/-! Real charge jets for all antisymmetric open source coefficients.
The same norm controls the sample in every entry of every minor. -/

noncomputable section
open UV.SectorPlane UV.HeatLinkMarks UV.WilsonCharge UV.BoundedHop
open scoped ContDiff ComplexInnerProductSpace
namespace UV.ChargeGrowth

variable {X : Type} {W : X → ℝ}

theorem jets_linear {E : Type} [NormedRing E] [NormedAlgebra ℝ E] {f : X → ℝ → E}
    (L : E →L[ℝ] ℂ) (hf : Jets W f) : Jets W (fun x t => L (f x t)) := by
  refine ⟨fun x => L.contDiff.comp (hf.smooth x),?_⟩
  intro n
  have he (x : X) : iteratedDeriv n (fun t => L (f x t)) = fun t => L (iteratedDeriv n (f x) t) := by
    induction n with
    | zero => simp only [iteratedDeriv_zero]
    | succ n ih =>
      rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
      exact funext fun t =>
        (L.hasFDerivAt.comp_hasDerivAt t (diff_at_order (hf.smooth x) n t).hasDerivAt).deriv
  obtain ⟨C,hc,k,hk⟩ := hf.bound n
  refine ⟨‖L‖*C,mul_nonneg (norm_nonneg _) hc,k,fun x t => ?_⟩
  change ‖iteratedDeriv n (fun u => L (f x u)) t‖ ≤ _
  rw [he,mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hk x t) (norm_nonneg _))

variable {I : Type} (hw : ∀ x, 1 ≤ W x)
include hw in
theorem jets_sum (s : Finset I) (f : I → X → ℝ → ℂ) (hf : ∀ i, Jets W (f i)) :
    Jets W (fun x t => ∑ i ∈ s, f i x t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact jets_const _ _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact jets_add hw (hf i) ih

include hw in
theorem jets_prod (s : Finset I) (f : I → X → ℝ → ℂ) (hf : ∀ i, Jets W (f i)) :
    Jets W (fun x t => ∏ i ∈ s, f i x t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact jets_const _ _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact jets_mul hw (hf i) ih

include hw in
theorem jets_det {n : ℕ} (A : X → ℝ → Matrix (Fin n) (Fin n) ℂ)
    (ha : ∀ i j, Jets W (fun x t => A x t i j)) :
    Jets W (fun x t => (A x t).det) := by
  simp only [Matrix.det_apply,Units.smul_def,zsmul_eq_mul]
  apply jets_sum hw _ _
  intro σ
  exact jets_mul hw (jets_const _ _) (jets_prod hw _ _ (fun i => ha _ _))

theorem minor_jets (b : NormalReciprocalBasis) {σ m : ℝ} (hs : 0 < σ) (hm : 0 < m)
    (F : X → UV.BoundedHop.Field) (hp : ∀ x, LatticePeriodic b (F x).A)
    (h : ∀ x, 1 ≤ (F x).M) {n : ℕ} (v w : Fin n → SpinSpace b) :
    Jets (fun x => (F x).M) (fun x t => openMinor hs hm t (F x).ha (hp x) v w) := by
  unfold openMinor
  apply jets_det h
  intro i j
  let L := ((innerSL ℂ (v i)).comp
    (ContinuousLinearMap.apply ℂ (SpinSpace b) (w j))).restrictScalars ℝ
  exact jets_linear L (resolvent_jets b hs hm F hp h)

end UV.ChargeGrowth