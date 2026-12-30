import UV.CriticalWilsonMixedNormQuotient
import UV.CriticalWilsonMixedNormCompact

/-! A deterministic bound and dominated convergence of the exact difference-quotient squares. Its constant is allowed to depend on the individual smooth field. -/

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

theorem quotient_bound :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (n : ℕ) (a : SpinPoint × SpinPoint),
      ‖quotient p e i (tick p.σ n) a‖ₑ^2 ≤ C := by
  obtain ⟨U,b⟩ := uniform D p.ha p.hp
  obtain ⟨C,_,z⟩ := coat_sup D.basis
  let S := max p.σ⁻¹ (|e| * (2*U))
  have s : p.σ⁻¹ ≤ S := le_max_left ..
  have t : |e| * (2*U) ≤ S := le_max_right ..
  have d := slope_price_pos
  have w := (inv_pos.mpr p.hs).trans_le s
  refine ⟨(ENNReal.ofReal (slopePrice*S)*ENNReal.ofReal (C/p.σ^5))^2,by finiteness,?_⟩
  intro n a
  apply pow_le_pow_left'
  apply enorm_smul_le.trans
  apply (mul_le_mul_left' (endpoint_move p e (bounded_gradient b p.hs p.h1)
    s t i _ (tick_le p.hs n) a.1 a.2) _).trans
  have v := tick_pos p.hs n
  rw [← mul_assoc,←ofReal_norm_eq_enorm,Real.norm_of_nonneg (by positivity),
    ←ENNReal.ofReal_mul (by positivity),abs_of_pos v,mul_left_comm,
    inv_mul_cancel₀ v.ne',mul_one]
  exact mul_le_mul_left' (z p.hs p.h1 _) _

theorem axis_limit :
    Tendsto (fun n => ∫⁻ a, ‖quotient p e i (tick p.σ n) a‖ₑ ^ 2
      ∂(spinVolume D.basis).prod (spinVolume D.basis)) atTop
      (𝓝 (axisSquare D p.σ e p.F.A i)) := by
  obtain ⟨C,c,b⟩ := quotient_bound p e i
  obtain ⟨U,j⟩ := uniform D p.ha p.hp
  exact tendsto_lintegral_of_dominated_convergence (fun _ => C)
    (fun n => (quotient_meas p e i (tick p.σ n)).enorm.pow_const 2)
    (fun n => ae_of_all _ (b n)) (by
      rw [lintegral_const]
      exact ENNReal.mul_ne_top c (measure_ne_top _ _))
    (ae_of_all _ (fun q => ENNReal.Tendsto.pow (quotient_limit p e i j q).enorm))


end UV.CriticalWilson.MixedNorm
