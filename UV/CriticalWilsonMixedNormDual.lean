import UV.CriticalWilsonMixedNormCap

/-! The dual estimate behind integration of a family of moment bounds. Testing only bounded truncations avoids assuming integrability of the answer. -/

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

theorem dual (hp : 1 < p) (hf : Measurable (Function.uncurry K))
    (h : ∀ y, Cap μ p (fun x => K x y) (B y)) {u : X → ℝ≥0∞}
    (hu : Measurable u) (ub : ∀ x, u x ≤ ∫⁻ y, K x y ∂ν)
    (fin : (∫⁻ x, u x^p ∂μ) ≠ ⊤) :
    (∫⁻ x, u x^p ∂μ) ≤ (∫⁻ y, B y ∂ν)^p := by
  let a := ∫⁻ x, u x^p ∂μ
  let q := Real.conjExponent p
  have pq : Real.HolderConjugate p q := Real.HolderConjugate.conjExponent hp
  have hp0 := zero_lt_one.trans hp
  have hq0 := zero_lt_one.trans (Real.holderConjugate_iff.mp pq.symm).1
  by_cases hz : a = 0
  · exact hz.trans_le bot_le
  let v := fun x => u x^(p-1)
  have mv : Measurable v := hu.pow_const _
  have eq : (∫⁻ x, v x^q ∂μ) = a := by
    simp only [v,←ENNReal.rpow_mul,pq.sub_one_mul_conj,a]
  have first (y : Y) : (∫⁻ x, K x y * v x ∂μ) ≤ B y * a^(1/q) := by
    have w := ENNReal.lintegral_mul_le_Lp_mul_Lq μ pq
      (h y).meas.aemeasurable mv.aemeasurable
    rw [eq] at w
    exact w.trans (mul_le_mul_right' ((h y).root hp0) _)
  have main : a ≤ (∫⁻ y, B y ∂ν) * a^(1/q) := by
    calc
      _ ≤ ∫⁻ x, ∫⁻ y, K x y * v x ∂ν ∂μ := by
        apply lintegral_mono
        intro x
        have mx : Measurable (K x) := hf.comp (measurable_const.prodMk measurable_id)
        dsimp only
        rw [lintegral_mul_const _ mx]
        apply le_trans (b:=u x * v x)
        · exact le_of_eq (by
            change _ = u x * u x^(p-1)
            have z := ENNReal.rpow_add_of_nonneg (x:=u x) 1 (p-1) zero_le_one
              (sub_nonneg.mpr hp.le)
            rwa [ENNReal.rpow_one,show 1+(p-1)=p by ring] at z)
        exact mul_le_mul_right' (ub x) _
      _ = ∫⁻ y, ∫⁻ x, K x y * v x ∂μ ∂ν :=
        lintegral_lintegral_swap (hf.mul (mv.comp measurable_fst)).aemeasurable
      _ ≤ ∫⁻ y, B y * a^(1/q) ∂ν := lintegral_mono first
      _ = _ := lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity) fin)
  apply (ENNReal.rpow_le_rpow_iff (by positivity : 0 < p⁻¹)).mp
  rw [ENNReal.rpow_rpow_inv hp0.ne']
  apply (ENNReal.mul_le_mul_right (ne_of_gt (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hz)
    (by positivity : 0 ≤ 1/q))) (ENNReal.rpow_ne_top_of_nonneg (by positivity) fin)).mp
  rw [one_div,←ENNReal.rpow_add _ _ hz fin,pq.inv_add_inv_eq_one,ENNReal.rpow_one]
  simpa only [one_div] using main


end UV.CriticalWilson.MixedNorm
