import UV.AxialHeatVariation

/-! Compare traces along two simultaneous perturbations without choosing differentiable eigenvectors. -/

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

variable {α β : Type} {a : ℝ}


def pair (t d b : ℝ) := H t (d-b)+H t (d- -b)-2*H t d

def linear (A : Channel d) (t b : ℝ) (i : A.index) :=
  slope t (A.eigenvalue i)*(change (d-b) d (A.basis i)+change (d- -b) d (A.basis i))

theorem heat_pair_upper (A : Channel d) (ht : 0<t) {m : A.index → ℝ}
    (hm : HasSum m r) (he : ∀ i,linear A t b i ≤ m i) :
    pair t d b ≤ r+bendBudget t*((F d-F (d-b))^2+(F d-F (d- -b))^2) := by
  let B := shiftBasis (d-b)
  let C := shiftBasis (d- -b)
  obtain ⟨u,hu,hu'⟩ := column_sum (d-b) d A.basis
  obtain ⟨v,hv,hv'⟩ := column_sum (d- -b) d A.basis
  rw [sub_sq_comm (F (d-b))] at hu'
  rw [sub_sq_comm (F (d- -b))] at hv'
  have hupp := hm.add ((hu.add hv).mul_left (bendBudget t))
  have hlo := (((heat_columns B ht A.basis).2.add (heat_columns C ht A.basis).2).sub
    ((heat_sum A ht).mul_left 2))
  refine le_trans (hasSum_le ?_ hlo hupp) (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add hu' hv') (bend_nn ht)))
  intro i
  have h := he i
  unfold linear at h
  linarith only [h,heat_column_bound B A ht i,heat_column_bound C A ht i]

theorem change_eq (b d : ℝ) (x : RealRadialL2) :
    change b d x=⟪x,shiftedGreen b x⟫_ℝ-⟪x,shiftedGreen d x⟫_ℝ := by
  rw [change,delta,ContinuousLinearMap.sub_apply,inner_sub_right]

theorem change_order (h : |d| ≤ |b|) (x : RealRadialL2) : change b d x ≤ 0 := by
  rw [change_eq]
  exact sub_nonpos.mpr (ordered h x)

theorem neutral_column (x : RealRadialL2) (hb : b≠0) :
    change b 0 x ≤ -|b| * (surface 0 b x/ |b|)^2 := by
  have h := order_boundary 0 b x
  rw [abs_zero,sub_zero] at h
  have hp := abs_pos.mpr hb
  rw [change_eq]
  field_simp
  linarith

end UV.AxialGreen
