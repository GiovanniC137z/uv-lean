import UV.CriticalWilsonMixedNormGauss
import UV.ZeroFlatHeatLaw

/-! Uniform moment estimates of the vector-valued Maxwell readout. The four real components remain on one probability space. -/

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
variable (D : ChordFrame) {r σ : ℝ} (hr : 0<r) (r1 : r≤1) (hs : 0<σ) (s : ℝ)
variable {p : ℝ} (hp : 1 ≤ p)

theorem four_le (x : V) : ‖x‖ₑ ≤ ∑ i, ‖x i‖ₑ := by
  simp_rw [←ofReal_norm_eq_enorm]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)

theorem four {f : Sample → Fin 4 → ℝ} {c : ℝ} (n : 0 ≤ c)
    (h : ∀ i, Cap μ₄ p (fun X => ‖f X i‖ₑ) (ENNReal.ofReal c)) (hp : 1 ≤ p) :
    Cap μ₄ p (fun X => ∑ i, ‖f X i‖ₑ) (ENNReal.ofReal (4*c)) := by
  have a := fin (K:=fun X i => ‖f X i‖ₑ) (B:=fun _ => ENNReal.ofReal c) hp h
  rw [show 4*c = ∑ _ : Fin 4, c by simp,ENNReal.ofReal_sum_of_nonneg (fun _ _ => n)]
  exact a

def fieldPrice (D : ChordFrame) (s : ℝ) := 4*cost (fieldCost D s)

theorem field_pos : 0 < fieldPrice D s := mul_pos (by norm_num) (cost_pos _)

def fieldBound (D : ChordFrame) (s r p : ℝ) := fieldPrice D s * √p / r

include hr in
theorem field_nn : 0 ≤ fieldBound D s r p :=
  div_nonneg (mul_nonneg (field_pos _ _).le (sqrt_nonneg _)) hr.le

include hr r1 hp in
theorem field_cap (x : V) :
    Cap μ₄ p (fun X => ‖field D s r X x‖ₑ) (ENNReal.ofReal (fieldBound D s r p)) := by
  have ep := zero_lt_one.trans_le hp
  have cp := cost_pos (fieldCost D s)
  have a := four (f:=fun X i => r * field D s r X x i)
    (c:=cost (fieldCost D s)*√p) (by positivity)
    (fun i => gaussian hp (field_normal D hr r1 s i x)) hp
  have g := a.mul (ENNReal.ofReal r⁻¹) ep.le
  rw [←ENNReal.ofReal_mul (by positivity),
    show r⁻¹*(4*(cost (fieldCost D s)*√p)) = fieldBound D s r p by
      unfold fieldBound fieldPrice;ring] at g
  apply g.dom _ _ ep.le
  · exact ((base_meas D hr s).comp (measurable_id.prodMk measurable_const)).enorm
  · intro X
    apply (four_le _).trans
    simp_rw [Finset.mul_sum,←Real.enorm_of_nonneg (inv_nonneg.mpr hr.le),←enorm_mul,
      inv_mul_cancel_left₀ hr.ne']
    exact le_rfl


end UV.CriticalWilson.MixedNorm
