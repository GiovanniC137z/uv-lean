import UV.CriticalWilsonExponentialRoom

/-! Absorb any fixed polynomial cost into half of the exponential saving, uniformly over the whole radial interval. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.Exponential

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop
open UV.WilsonCharge ProbabilityTheory
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open UV.RelativeSoft.FlatPhoton
open scoped NNReal
local notation "V" => OSFourSpace
local notation "μ₄" => commonGaussian 4
open UV.CellSpectrum UV.ChargeGrowth UV.HeatLinkDeterminant
open UV.CriticalWilson.Chords UV.CriticalWilson.MixedNorm
attribute [local instance] Measure.Subtype.measureSpace


theorem polynomial {γ c : ℝ} (g : 0 < γ) (p : 0 < c) (z : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : DepthPoint,
      t.val^z ≤ A * exp (taper t.val c γ) := by
  obtain ⟨n,h⟩ := exists_nat_gt (-z/γ)
  have hn := (div_lt_iff₀ g).mp h
  refine ⟨(n.factorial:ℝ)/c^n,by positivity,fun t => ?_⟩
  have a := t.property.1
  have l := Real.rpow_le_rpow_of_exponent_ge a t.property.2
    (show -γ*(n:ℝ) ≤ z by linarith)
  apply l.trans
  rw [Real.rpow_mul_natCast a.le]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.pow_div_factorial_le_exp (taper t.val c γ) (by unfold taper; positivity) n)
    (by positivity))
  unfold taper
  rw [mul_pow]
  apply le_of_eq
  field_simp

theorem absorb {γ c : ℝ} (g : 0 < γ) (p : 0 < c) (z : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : DepthPoint,
      t.val^z * exp (-(taper t.val c γ)) ≤ A * exp (-(taper t.val (c/2) γ)) := by
  obtain ⟨A,h,b⟩ := polynomial g (half_pos p) z
  refine ⟨A,h,fun t => ?_⟩
  apply (mul_le_mul_of_nonneg_right (b t) (exp_pos _).le).trans_eq
  rw [mul_assoc,←exp_add,taper,taper]
  congr 2
  ring


end UV.CriticalWilson.Exponential
