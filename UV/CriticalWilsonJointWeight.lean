import UV.CriticalWilsonJointBudget
import UV.CriticalWilsonGraphAbsolute

/-! Radial domination for the free determinant with any prescribed finite inverse powers. This needs only d − 1 > 2α. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson.Chords

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
open UV.MarkedRoot.OrderedAction UV.CurvatureWick UV.ResumeCurvatureSmooth
open UV.FurtherCurvatureShell UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
local notation "μ" => commonGaussian 4
open UV.BoundedHop UV.ResumeCurvatureDistributions Matrix
open UV.HeatLinkMarks.ElectricOrders
variable (B : Chords) {l : ℕ} (v w : Fin l → SpinSpace B.D.basis)
variable (t : DepthPoint) {J : Sample → ℂ}

variable (G : Ground)
local notation "ν" => (volume : Measure DepthPoint)

def radialCost (n : ℕ) (r : DepthPoint) :=
  G.rho r * B.det r 0 0 * ((B.σ r)^(6*n))⁻¹ * ((r.val⁻¹)^12)^(n*n)

theorem radialCost_nn (n : ℕ) (r : DepthPoint) : 0 ≤ B.radialCost G n r := by
  have h := rho_nn G r
  have p := zero_le_one.trans (B.det_one r 0 0)
  have hs := B.pos r
  have hr := r.property.1
  unfold radialCost
  positivity

def exponentCost (n : ℕ) : ℝ := (B.α / 2) * (6*n) + 12 * (n*n : ℕ)

theorem radialCost_eq (n : ℕ) (r : DepthPoint) :
    B.radialCost G n r = tiltedDensity B.D.reciprocal B.m B.α (B.exponentCost n) G.u r := by
  have hp := r.property.1
  have hr : r.val⁻¹ = exp (-log r.val) := by rw [Real.exp_neg,Real.exp_log hp]
  rw [radialCost,B.free_val,B.width_eq,Ground.rho,tiltedDensity,exponentCost,
    Real.rpow_def_of_pos hp,←Real.exp_nat_mul,←Real.exp_neg,hr,
    ←Real.exp_nat_mul,←Real.exp_nat_mul]
  simp only [mul_assoc,←Real.exp_add,Nat.cast_mul,Nat.cast_ofNat]
  congr 2
  ring

theorem radialCost_int (gap : 2*B.α < G.d-1) (n : ℕ) :
    Integrable (B.radialCost G n) ν := by
  have k := div_pos (abs_pos.mpr G.hj) (sub_pos.mpr G.hd)
  have hn : 0 ≤ B.exponentCost n := by have := B.hα; unfold exponentCost; positivity
  obtain ⟨_,_,hi,_⟩ := charged_lapse_tail B.D.reciprocal B.hm B.hα G.hd (abs_pos.mpr G.hj)
    G.u G.g G.cont G.tip G.interior G.first G.second gap hn k (by
      rw [div_lt_div_iff_of_pos_right (sub_pos.mpr G.hd)]
      linarith [abs_pos.mpr G.hj])
  rw [funext (B.radialCost_eq G n)]
  exact (integrableOn_iff_comap_subtypeVal measurableSet_Ioc).mp hi

end UV.CriticalWilson.Chords
