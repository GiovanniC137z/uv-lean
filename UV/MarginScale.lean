import UV.MarginSmooth

/-! Control of the turning radius by the ground eigenvalue and sharp profile power. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.RadialMargin
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open UV.WeightedRadial UV.WeightedRadialSource UV.WeightedRadialCurvatureSource
local notation "μ" => radialMeasure
variable {r q A B δ ε E z : ℝ}


def radius (E δ B : ℝ) := (rate δ B/(2*E))^(1/6:ℝ)
def groundCost (q : ℝ) := 48*π^2+4*q^2
def factor (q δ : ℝ) := (2*δ^3*q*groundCost q/(1-δ^2))^(1/3:ℝ)

theorem rate_pos (hb : 0<B) (hd : 0<δ) (hd' : δ<1) : 0<rate δ B :=
  mul_pos (by nlinarith) (sq_pos_of_pos hb)

theorem root (hb : 0<B) (hd : 0<δ) (hd' : δ<1) (he : 0<E) :
    0<radius E δ B ∧ 2*E*(radius E δ B^2)^3=rate δ B := by
  have h := rate_pos hb hd hd'
  unfold radius
  constructor
  · positivity
  rw [←pow_mul,←Real.rpow_mul_natCast (by positivity)]
  norm_num
  field_simp

theorem cost (ha : 0<A) (hq : 0<q) (hd : 0<δ) (hd' : δ<1) (hz : 0<z)
    (heq : 2*E*z^3=rate δ (q/A)) (h : E≤groundCost q * A^2) :
    δ*(q/A)/z ≤ factor q δ * A^(1/3:ℝ) := by
  have hm : 0<1-δ^2 := by nlinarith
  have hc : 0<groundCost q := by unfold groundCost;positivity
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) (by unfold factor;positivity)
  unfold factor
  rw [mul_pow,←Real.rpow_mul_natCast (by positivity),←Real.rpow_mul_natCast ha.le]
  norm_num
  have hh : (δ*(q/A)/z)^3=2*δ^3*q*E/((1-δ^2)*A) := by
    unfold rate at heq
    field_simp at heq ⊢
    linarith only [heq]
  rw [hh]
  field_simp
  simpa only [mul_comm] using h

end UV.RadialMargin
