import UV.PairDiracRepairParseval

/-! Pass the two consecutive one-variable Parseval identities through their full product measures. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

theorem row_fubini {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] (f : X → Y → ℝ) (g : X → ℝ)
    (hf : Measurable (fun z : X × Y => f z.1 z.2))
    (hn : ∀ x y,0≤f x y) (hg : Integrable g μ)
    (he : ∀ x, Integrable (f x) ν ∧ (∫ y,f x y ∂ν) = g x) :
    Integrable (fun z : X × Y => f z.1 z.2) (μ.prod ν) ∧
      (∫ z : X × Y,f z.1 z.2 ∂μ.prod ν) = ∫ x,g x ∂μ := by
  have hi : Integrable (fun z : X × Y => f z.1 z.2) (μ.prod ν) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun x => (he x).1,?_⟩
    simp only [Real.norm_of_nonneg (hn _ _),fun x => (he x).2]
    exact hg
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp only [fun x => (he x).2]

def costTime (T : ℝ) (A : Edge) (x : ℝ) := ∫ y,‖A.val x y‖^2 ∂spanTime T

theorem time_sq {T : ℝ} (hT : 0≤T) (A : Edge) :
    Integrable (costTime T A) (spanTime T) ∧
    (∫ x,costTime T A x ∂spanTime T) ≤ (A.bound*T)^2 := by
  have hf : Integrable (fun z : ℝ × ℝ => ‖A.val z.1 z.2‖^2)
      ((spanTime T).prod (spanTime T)) :=
    Integrable.of_bound (A.measurable.norm.pow_const 2).aestronglyMeasurable
      (A.bound^2) (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (A.bounded _ _) 2)
  refine ⟨hf.integral_prod_left,?_⟩
  unfold costTime
  rw [←integral_prod _ hf]
  have h := integral_mono hf (integrable_const (A.bound^2))
    (fun z => pow_le_pow_left₀ (norm_nonneg _) (A.bounded z.1 z.2) 2)
  refine h.trans_eq ?_
  rw [integral_prod _ (integrable_const _)]
  simp only [integral_const,time_mass hT,smul_eq_mul]
  ring

theorem head_hs {T : ℝ} (hT : 0≤T) (A : Edge) :
    Integrable (fun z : ℝ × ℝ => ‖tailWave T A z.2 z.1‖^2)
      ((spanTime T).prod volume) ∧
    (∫ z : ℝ × ℝ,‖tailWave T A z.2 z.1‖^2 ∂(spanTime T).prod volume) =
      2*π * (∫ x,costTime T A x ∂spanTime T) := by
  have h := row_fubini (spanTime T) volume (fun x v => ‖tailWave T A v x‖^2)
    (fun x => 2*π*costTime T A x) (((tail_meas T A).comp measurable_swap).norm.pow_const 2)
    (fun _ _ => sq_nonneg _) ((time_sq hT A).1.const_mul _)
    (fun x => angular_reverse hT (A.val x)
      (A.measurable.comp (measurable_const.prodMk measurable_id)) A.bound (A.bounded x))
  rw [integral_const_mul] at h
  exact h

end UV.FixedShell
