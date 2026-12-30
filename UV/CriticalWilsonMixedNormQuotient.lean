import UV.CriticalWilsonMixedNormEndpoint

/-! Measurability and convergence of normalized endpoint differences on the physical spin cell, including their squared moduli. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.MixedNorm

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop
open UV.WilsonCharge ProbabilityTheory
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open UV.RelativeSoft.FlatPhoton
open scoped NNReal
local notation "V" => OSFourSpace
local notation "μ₄" => commonGaussian 4
open UV.RelativeSoft.Chord UV.CellSpectrum
variable {D : ChordFrame} (p : Point D) {σ : ℝ} (e : ℝ) (i : Fin 4)
variable {A : V → V} {U : ℝ} (x y : SpinPoint)

def tick (σ : ℝ) (n : ℕ) := σ*((n:ℝ)+1)⁻¹

theorem tick_pos (hs : 0<σ) (n : ℕ) : 0 < tick σ n := by unfold tick; positivity
theorem tick_le (hs : 0<σ) (n : ℕ) : |tick σ n| ≤ σ := by
  rw [abs_of_pos (tick_pos hs n),tick]
  exact mul_le_of_le_one_right hs.le (inv_le_one_of_one_le₀ (by simp))

theorem tick_limit (hs : 0<σ) : Tendsto (tick σ) atTop (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,.of_forall fun n => (show tick σ n ≠ 0 from (tick_pos hs n).ne')⟩
  have l : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
  simpa only [tick,mul_zero] using l.const_mul σ

def quotient (t : ℝ) (a : SpinPoint × SpinPoint) :=
  t⁻¹ • (delta p e (step i t)).val a.1 a.2

theorem quotient_meas (t : ℝ) : Measurable (quotient p e i t) :=
  (delta p e (step i t)).measurable.const_smul _

theorem quotient_limit (a : ShiftBound p.F.A U) (q : SpinPoint × SpinPoint) :
    Tendsto (fun n => quotient p e i (tick p.σ n) q) atTop
      (𝓝 (axisDerivative D.basis p.σ e p.F.A i q.1 q.2)) := by
  have t := (shifted_derivative e i q.1 q.2 D.basis p.hs p.h1 a).tendsto_slope_zero.comp
    (tick_limit p.hs)
  have b (t : ℝ) : quotient p e i t q = t⁻¹ •
      (shiftedEntry D.basis p.σ e p.F.A i q.1 q.2 (0+t) -
       shiftedEntry D.basis p.σ e p.F.A i q.1 q.2 0) := by
    simp only [shiftedEntry,step,zero_smul,add_zero,zero_add]
    rfl
  simp_rw [b]
  exact t

theorem derivative_meas (a : ShiftBound p.F.A U) : Measurable (Function.uncurry
    (axisDerivative D.basis p.σ e p.F.A i)) :=
  measurable_of_tendsto_metrizable' (f:=fun n => quotient p e i (tick p.σ n))
    atTop (fun n => quotient_meas p e i (tick p.σ n)) (tendsto_pi_nhds.mpr (quotient_limit p e i a))

def axisSquare (D : ChordFrame) (σ e : ℝ) (A : V → V) (i : Fin 4) :=
  ∫⁻ a : SpinPoint × SpinPoint, ‖axisDerivative D.basis σ e A i a.1 a.2‖ₑ^2
    ∂(spinVolume D.basis).prod (spinVolume D.basis)


end UV.CriticalWilson.MixedNorm
