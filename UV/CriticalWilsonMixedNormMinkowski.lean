import UV.CriticalWilsonMixedNormDual

/-! Minkowski's integral inequality in the form used for positions, chord parameters, and all lattice lifts. The endpoint exponent one follows from Tonelli. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.MixedNorm

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop
open UV.WilsonCharge ProbabilityTheory
open scoped NNReal
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
variable {p : ℝ} {f g : X → ℝ≥0∞} {c d : ℝ≥0∞}
variable [IsProbabilityMeasure μ] [SFinite ν] {K : X → Y → ℝ≥0∞} {B : Y → ℝ≥0∞}

theorem integrate (hp : 1 ≤ p) (hf : Measurable (Function.uncurry K))
    (h : ∀ y, Cap μ p (fun x => K x y) (B y)) :
    Cap μ p (fun x => ∫⁻ y, K x y ∂ν) (∫⁻ y, B y ∂ν) := by
  have mf : Measurable (fun x => ∫⁻ y, K x y ∂ν) := hf.lintegral_prod_right
  refine ⟨mf,?_⟩
  rcases hp.eq_or_lt with e|e
  · subst p
    simp only [ENNReal.rpow_one]
    rw [lintegral_lintegral_swap hf.aemeasurable]
    exact lintegral_mono (fun y => by simpa only [ENNReal.rpow_one] using (h y).bound)
  have ep := zero_lt_one.trans e
  let a (n : ℕ) (x : X) := (n:ℝ≥0∞) ⊓ ∫⁻ y, K x y ∂ν
  have m (n : ℕ) : Measurable (a n) := measurable_const.inf mf
  have u (x : X) : (∫⁻ y, K x y ∂ν)^p = ⨆ n, (a n x)^p := by
    have z : (⨆ n, a n x) = ∫⁻ y, K x y ∂ν := by
      rw [show (⨆ n, a n x) = _ from (iSup_inf_eq (fun n : ℕ => (n:ℝ≥0∞)) _).symm,
        ENNReal.iSup_natCast,top_inf_eq]
    exact ((ENNReal.orderIsoRpow p ep).map_iSup (fun n => a n x)).symm.trans
      (congrArg (fun w : ℝ≥0∞ => w ^ p) z) |>.symm
  simp_rw [u]
  have inc : Monotone (fun n x => (a n x)^p) := fun i j hij x =>
    ENNReal.rpow_le_rpow (inf_le_inf_right _ (Nat.cast_le.mpr hij)) ep.le
  rw [lintegral_iSup (fun n => (m n).pow_const _) inc]
  refine iSup_le (fun n => dual e hf h (m n) (fun x => inf_le_right) ?_)
  apply ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg ep.le (ENNReal.natCast_ne_top n))
  exact (lintegral_mono (fun x => ENNReal.rpow_le_rpow (show a n x ≤ (n:ℝ≥0∞) from
    inf_le_left) ep.le)).trans (by simp)

theorem sum [Countable Y] [MeasurableSingletonClass Y] (hp : 1 ≤ p)
    (h : ∀ y, Cap μ p (fun x => K x y) (B y)) :
    Cap μ p (fun x => ∑' y, K x y) (∑' y, B y) := by
  have m : Measurable (Function.uncurry K) := measurable_from_prod_countable_left
    (fun y => (h y).meas)
  simpa only [lintegral_count] using integrate (ν:=Measure.count) hp m h

theorem fin [Fintype Y] [MeasurableSingletonClass Y] (hp : 1 ≤ p)
    (h : ∀ y, Cap μ p (fun x => K x y) (B y)) :
    Cap μ p (fun x => ∑ y, K x y) (∑ y, B y) := by
  simpa only [tsum_fintype] using sum hp h


end UV.CriticalWilson.MixedNorm
