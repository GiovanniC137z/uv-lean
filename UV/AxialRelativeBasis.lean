import UV.AxialOrder
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The trace and trace norm of each radial difference in any real orthonormal basis. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialGreen

open UV.CollarEigenmode UV.ExpandedNeutralRadial UV.RoughCurvature UV.QuarticTrace
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
local notation "μ" => radialMeasure
local notation "J" => Ioc (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩
variable {r s d b z w t v : ℝ}


open scoped Function

theorem basis_countable {ι : Type*} (B : HilbertBasis ι ℝ RealRadialL2) : Countable ι := by
  letI : Fact ((2:ℝ≥0∞)≠∞) := ⟨by norm_num⟩
  have hd : Pairwise (Disjoint on (fun i => Metric.ball (B i) (1 / 2 : ℝ))) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    have hsq : dist (B i) (B j) ^ 2 = 2 := by
      rw [dist_eq_norm, @norm_sub_sq ℝ]
      rw [B.orthonormal.norm_eq_one, B.orthonormal.norm_eq_one,
        B.orthonormal.inner_eq_zero hij]
      norm_num
    nlinarith [dist_nonneg (x := B i) (y := B j)]
  exact hd.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => ⟨B i, Metric.mem_ball_self (by norm_num)⟩)

theorem compact (d : ℝ) : IsCompactOperator (shiftedGreen d) := by
  unfold shiftedGreen
  split
  · exact neutralGreenOperator_compact
  · exact greenOperator_compact _

theorem symmetric (d : ℝ) : (shiftedGreen d).toLinearMap.IsSymmetric := by
  unfold shiftedGreen
  split
  · exact neutralGreenOperator_symmetric
  · exact greenOperator_symmetric _

def delta (d b : ℝ) := shiftedGreen d-shiftedGreen b

theorem delta_basis (d b : ℝ) :
    ∃ (ι : Type) (B : HilbertBasis ι ℝ RealRadialL2) (L : ι → ℝ),
      ∀ i,delta d b (B i)=L i • B i :=
  compact_symmetric_eigenbasis _ ((compact d).sub (compact b)) ((symmetric d).sub (symmetric b))

theorem delta_sum (d b : ℝ) {ι : Type} (B : HilbertBasis ι ℝ RealRadialL2) (L : ι → ℝ)
    (h : ∀ i,delta d b (B i)=L i • B i) :
    HasSum L (F d-F b) ∧ HasSum (fun i => |L i|) |F d-F b| := by
  letI := basis_countable B
  have e (i) : ⟪B i,shiftedGreen d (B i)⟫_ℝ-⟪B i,shiftedGreen b (B i)⟫_ℝ=L i := by
    rw [←inner_sub_right]
    change ⟪B i,delta d b (B i)⟫_ℝ=_
    rw [h,real_inner_smul_right,real_inner_self_eq_norm_sq,B.orthonormal.norm_eq_one,one_pow,mul_one]
  have hm : HasSum L (F d-F b) := by
    simpa only [e] using (trace d B).sub (trace b B)
  refine ⟨hm,?_⟩
  rcases le_total |d| |b| with h|h
  · have hn (i) : 0≤L i := (e i) ▸ sub_nonneg.mpr (ordered h (B i))
    simpa only [abs_of_nonneg (hm.nonneg hn),abs_of_nonneg (hn _)] using hm
  have hn (i) : L i≤0 := (e i) ▸ sub_nonpos.mpr (ordered h (B i))
  have he : F d-F b ≤ 0 := by simpa using hm.neg.nonneg (fun i => neg_nonneg.mpr (hn i))
  simpa only [abs_of_nonpos he,abs_of_nonpos (hn _)] using hm.neg

end UV.AxialGreen
