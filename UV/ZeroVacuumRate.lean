import UV.ZeroChargeGrowth
import UV.ZeroHeatRestore

/-! No inverse-volume or sample-size restriction enters the charge
differentiation for a fixed positive width and positive mass. -/

noncomputable section
open MeasureTheory UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.WilsonCharge UV.BoundedHop UV.CellSpectrum
open scoped ContDiff
namespace UV.ChargeGrowth

theorem mark_scale_rate (D : ℕ → ℝ) (hd : ∀ k, 0 ≤ D k) {M : ℝ} (hm : 1 ≤ M) (n : ℕ) :
    markScale (fun k => D k * M ^ k) n ≤ markScale D n * M ^ n := by
  unfold markScale
  rw [add_mul,one_mul,Finset.sum_mul]
  refine add_le_add (one_le_pow₀ hm) (Finset.sum_le_sum (fun k hk => ?_))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (Finset.mem_range.mp hk)) (hd _)

variable {X : Type} (D : ChordFrame) {σ : ℝ} (hs : 0 < σ) (m : ℝ)
    (F : X → UV.BoundedHop.Field)

theorem vacuum_jets (h : ∀ x, 1 ≤ (F x).M)
    (ha : ∀ x, ContDiff ℝ ∞ (F x).A) (hp : ∀ x, LatticePeriodic D.basis (F x).A) :
    Jets (fun x => (F x).M) (fun x t => (scalarDet D hs (F x) m t : ℂ)) := by
  refine ⟨fun x => scalarDet_smooth D hs (F x) m (ha x) (hp x),?_⟩
  intro n
  let B := tableCost D.basis hs m
  have hb (k) : 0 ≤ B k := mul_nonneg (mul_nonneg (norm_nonneg _)
    (cost_nonneg D.basis hs k)) measureReal_nonneg
  have hc : 0 ≤ responseConstant (B 0) n := by unfold responseConstant; positivity
  have hn : 0 ≤ markScale B n :=
    add_nonneg zero_le_one (Finset.sum_nonneg (fun _ _ => hb _))
  refine ⟨responseConstant (B 0) n * markScale B n ^ n,
    mul_nonneg hc (pow_nonneg hn _),n*n,fun x t => ?_⟩
  have hm : 0 ≤ markScale (fun k => B k * (F x).M ^ k) n :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => mul_nonneg (hb _) (pow_nonneg (F x).hm _))
  refine (scalarDet_jet D hs (F x) m (ha x) (hp x) n t).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hm (mark_scale_rate B hb (h x) n) n) hc).trans_eq (by
      rw [mul_pow,mul_assoc,pow_mul])

end UV.ChargeGrowth