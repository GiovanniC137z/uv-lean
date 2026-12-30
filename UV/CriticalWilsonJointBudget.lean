import UV.CriticalWilsonJointInitial
import UV.CriticalWilsonJointRadius

/-! At zero charge each bordered coefficient is bounded by the actual free determinant, one inverse power of the width, and a polynomial in the size of the readout. All constants are fixed before both mode sets. -/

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

open Simultaneous

theorem finite_price (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : DepthPoint) (X : Sample) (q : Finset TorusMode),
      ‖response (B.boxSource v w t (spinBox q) X) n‖ ≤
        C * B.det t 0 0 * ((B.σ t)^(6*n))⁻¹ * (B.held t X).M^(n*n) := by
  obtain ⟨K,hK,hA⟩ := B.initial_matrix_bound l
  obtain ⟨D,hD,hd⟩ := bordered_budget B.D B.m v w
  let C := exp 1 * B.borderPrice v w * ((1+K) * markScale D n)^n
  have hc : 0 < C := by
    have h0 := B.borderPrice_pos v w
    have h1 := zero_lt_one.trans_le (marks_one n hD)
    unfold C
    positivity
  refine ⟨C,hc,fun r X q => ?_⟩
  let F := B.held r X
  let f := jointTable B.D (B.pos r) F v w B.m
  have hr : (f 0).1.re ≤ 0 := by
    change ((0:ℂ) - (Fintype.card (Fin l):ℂ)).re ≤ 0
    simp
  have hm := B.held_one r X
  have hs := B.pos r
  have h := relative_coefficient (f:=f) (spinBox q) (B.initial r X) (B.rowData v)
    (B.columnData w) rfl hr (B.initial_skew r X _) (hA r X _)
    (hd hs (B.small r) F hm) (joint_table_smooth B.D hs F v w B.m) n
  rw [B.initial_value] at h
  refine h.trans ?_
  let R := B.borderPrice v w
  have hp : 0 ≤ B.det r 0 0 := zero_le_one.trans (B.det_one _ _ _)
  have hb : 0 ≤ R := (B.borderPrice_pos v w).le
  have hS := price_scale hs (B.small r) hK hD hm n
  have hw : 0 ≤ ((1+K/(B.σ r)^3)*markScale
      (fun k => D k/(B.σ r)^3 * (B.held r X).M^k) n)^n := by
    have hu := zero_le_one.trans hm
    exact pow_nonneg (mul_nonneg (by positivity) (zero_le_one.trans
      (marks_one n (fun k => mul_nonneg (div_nonneg (hD k) (by positivity))
        (pow_nonneg hu k))))) n
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (B.free_price r q) hb) (exp_pos _).le) hS hw
    (mul_nonneg (exp_pos _).le (mul_nonneg hp hb))).trans_eq ?_
  unfold C R
  ring

end UV.CriticalWilson.Chords
