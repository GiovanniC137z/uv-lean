import UV.ContinueTwoBandSlabPositive
import UV.ContinueTwoBandSwitchedCycleBound
import UV.ContinueOrderedTorusMarks

/-! Switch each spatial hop at its original carrier time. The time
factors multiply the actual cyclic kernels before any vacuum expansion. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace UV.SectorPlane

def switchSlabInput (K : SlabKernel.Bounded TwoBandPoint) (h : ℝ → ℝ) (hh : Measurable h)
    (hb : ∀ t, |h t| ≤ 1) : SlabKernel.Bounded TwoBandPoint where
  val x y := (h y.1 : ℂ)*K.val x y
  measurable := (Complex.continuous_ofReal.measurable.comp (hh.comp (measurable_fst.comp measurable_snd))).mul K.measurable
  bound := K.bound
  nonneg := K.nonneg
  bounded x y := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans (K.bounded x y)

theorem switch_slab_pointwise (K : SlabKernel.Bounded TwoBandPoint) (h : ℝ → ℝ)
    (hh : Measurable h) (hb : ∀ t, |h t| ≤ 1) (x y : TwoBandPoint) :
    ‖(switchSlabInput K h hh hb).val x y‖ ≤ ‖K.val x y‖ := by
  change ‖(h y.1:ℂ)*_‖ ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb _)

theorem switch_slab_budget (μ : Measure TwoBandPoint) [IsFiniteMeasure μ] (K : SlabKernel.Bounded TwoBandPoint)
    (h : ℝ → ℝ) (hh : Measurable h) (hb : ∀ t, |h t| ≤ 1) {r : ℝ}
    (hrow : ∀ x, (∫ z, ‖K.val x z‖ ∂μ) ≤ r) (hcol : ∀ x, (∫ z, ‖K.val z x‖ ∂μ) ≤ r) :
    let S := switchSlabInput K h hh hb
    (∀ x, (∫ z, ‖S.val x z‖ ∂μ) ≤ r) ∧ (∀ x, (∫ z, ‖S.val z x‖ ∂μ) ≤ r) := by
  intro S
  constructor
  · intro x
    apply le_trans _ (hrow x)
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (Integrable.of_bound ((K.measurable.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable)
        K.bound (ae_of_all _ fun z => by simpa using K.bounded x z))
      (ae_of_all _ fun z => switch_slab_pointwise K h hh hb x z)
  · intro x
    apply le_trans _ (hcol x)
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (Integrable.of_bound ((K.measurable.comp (measurable_id.prodMk measurable_const)).norm.aestronglyMeasurable)
        K.bound (ae_of_all _ fun z => by simpa using K.bounded z x))
      (ae_of_all _ fun z => switch_slab_pointwise K h hh hb z x)

variable (T : ℝ) {A : TwoBandPoint → Spatial →L[ℝ] ℝ} (hA : Continuous A)
    {φ : TwoBandPoint → ℝ} (hφ : Continuous φ) {m : ℝ} (hm : 0 ≤ m) (q g : ℝ)
    {σ L₁ L₂ L₃ : ℝ} (hσ : 0 < σ) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (h : ℝ → ℝ) (hh : Measurable h) (hb : ∀ t, |h t| ≤ 1)

def switchedSlabCycle (n : ℕ) : ℂ :=
  let μ := twoBandSlabMeasure T L₁ L₂ L₃
  let K := fun u => switchSlabInput (twoBandBoundedSlabHop u hA hφ hm q g hσ h₁ h₂ h₃) h hh hb
  ∫ x, ∫ y, (SlabKernel.oddChain μ (K true) (K false) n).val x y * (K false).val y x ∂μ ∂μ

theorem switched_slab_cycle_real
    (hp : ∀ t k x, A (t,x+repairTorusMomentum L₁ L₂ L₃ k) = A (t,x)) (n : ℕ) :
    let C := switchedSlabCycle T hA hφ hm q g hσ h₁ h₂ h₃ h hh hb n
    C = conj C := by
  dsimp only [switchedSlabCycle]
  rw [SlabKernel.closed_cycle_vertex_integral]
  let w := fun v : Fin (2*n+2) → TwoBandPoint => ∏ i, h (v i).1
  have hw (v : Fin (2*n+2) → TwoBandPoint) : w (twoBandReversePolygon v) = w v :=
    Equiv.prod_comp (Fin.revPerm.trans (Equiv.addRight (1 : Fin (2*n+2)))) (fun i => h (v i).1)
  let K := fun u => switchSlabInput (twoBandBoundedSlabHop u hA hφ hm q g hσ h₁ h₂ h₃) h hh hb
  have he (v : Fin (2*n+2) → TwoBandPoint) :
      (∏ i : Fin (2*n+2), (SlabKernel.cycleSlot (K false) (K true) i).val (v i) (v (finRotate _ i))) =
        (w v:ℂ)*twoBandSlabPolygon n A φ m q g σ L₁ L₂ L₃ v := by
    have hk (i : Fin (2*n+2)) : (SlabKernel.cycleSlot (K false) (K true) i).val (v i) (v (finRotate _ i)) =
        (h (v (i+1)).1:ℂ)*twoBandSlabHopKernel (!(decide (i.val%2=0))) A φ m q g σ L₁ L₂ L₃ (v i) (v (i+1)) := by
      rw [finRotate_succ_apply]; unfold SlabKernel.cycleSlot
      split_ifs with hi <;> simp [hi,K,switchSlabInput,twoBandBoundedSlabHop]
    simp_rw [hk,Finset.prod_mul_distrib]
    congr 1
    rw [show (w v:ℂ) = ∏ i, (h (v i).1:ℂ) by simp [w]]
    exact Equiv.prod_comp (Equiv.addRight (1 : Fin (2*n+2))) (fun i => (h (v i).1:ℂ))
  change (∫ v : Fin (2*n+2) → TwoBandPoint, ∏ i : Fin (2*n+2), (SlabKernel.cycleSlot (K false) (K true) i).val (v i) (v (finRotate _ i)) ∂_) = conj (∫ v : Fin (2*n+2) → TwoBandPoint, ∏ i : Fin (2*n+2), (SlabKernel.cycleSlot (K false) (K true) i).val (v i) (v (finRotate _ i)) ∂_)
  simp_rw [he]
  exact twoBand_slab_weighted_polygon_real n T A φ m q g σ L₁ L₂ L₃ hp w hw

end UV.SectorPlane
