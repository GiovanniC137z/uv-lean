import UV.CriticalWilsonAllPowers

/-! All L² Maxwell insertions are allowed on the same probability space. The moment estimate uses the square of the very same weight, allowing arbitrary correlations. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace

local notation "μ" => commonGaussian 4

structure Insert (J:Sample→ℂ):Prop where
  meas:Measurable J
  square:Integrable (fun X=>‖J X‖^2) μ

def amount (J:Sample→ℂ):=∫ X,‖J X‖^2 ∂μ
theorem amount_nn (J:Sample→ℂ):0≤amount J:=integral_nonneg fun _=>sq_nonneg _

theorem constant_insert (c:ℂ):Insert (fun _=>c):=⟨measurable_const,integrable_const _⟩

variable {T:ℕ→ℝ} {U:Sample→ℝ} {J:Sample→ℂ} (b:Budget T U) (h:Insert J)

include b h in
theorem Budget.weight (n:ℕ):
    Integrable (fun X=>U X^n*‖J X‖) μ ∧ (∫ X,U X^n*‖J X‖ ∂μ)≤|T (n*2)| + amount J:=by
  have l (X:Sample): ‖U X^n*‖J X‖‖ ≤ U X^(n*2)+‖J X‖^2:=by
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (b.nn X) n) (norm_nonneg _)),pow_mul]
    nlinarith only [sq_nonneg (U X^n-‖J X‖),sq_nonneg (U X^n),sq_nonneg ‖J X‖]
  have d:Integrable (fun X=>U X^(n*2)+‖J X‖^2) μ:=(b.integ _).add h.square
  have z:=d.mono' ((b.meas.pow_const n).mul h.meas.norm).aestronglyMeasurable (.of_forall l)
  refine ⟨z,(integral_mono z d (fun X=>(le_abs_self _).trans (l X))).trans ?_⟩
  rw [integral_add (b.integ _) h.square]
  exact add_le_add ((b.bound _).trans (le_abs_self _)) le_rfl

theorem measurable_jet {Y:Type*} [MeasurableSpace Y] {f:Y→ℝ→ℂ}
    (a:∀ y,ContDiff ℝ ∞ (f y)) (d:∀ e,Measurable (fun y=>f y e))
    (n:ℕ) (e:ℝ):Measurable (fun y=>iteratedDeriv n (f y) e):=by
  induction n generalizing e with
  | zero =>simpa only [iteratedDeriv_zero] using d e
  | succ n ih =>
    let r (k : ℕ) := ((k:ℝ)+1)⁻¹
    have hr : Tendsto r atTop (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop),?_⟩
      exact .of_forall fun k => (show r k ≠ 0 by dsimp [r]; positivity)
    apply measurable_of_tendsto_metrizable' atTop
      (fun k : ℕ => ((ih (e+r k)).sub (ih e)).const_smul (r k)⁻¹)
    apply tendsto_pi_nhds.mpr
    intro y
    rw [iteratedDeriv_succ]
    exact (diff_at_order (a y) n e).hasDerivAt.tendsto_slope_zero.comp hr


end UV.CriticalWilson
