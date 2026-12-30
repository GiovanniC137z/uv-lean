import UV.AxialHeatTaylor

/-! Two changes of basis. The eigenbases at different shifts need not commute. -/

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


variable (B : HilbertBasis β ℝ RealRadialL2) (m : β → ℝ)
def means (x : RealRadialL2) := ∑' i,m i*⟪B i,x⟫_ℝ^2

theorem sq_sum (x : RealRadialL2) : HasSum (fun i => ⟪B i,x⟫_ℝ^2) (‖x‖^2) := by
  rw [←real_inner_self_eq_norm_sq]
  exact (B.hasSum_inner_mul_inner x x).congr_fun fun i => by rw [sq,real_inner_comm (B i) x]

theorem rows (C : HilbertBasis α ℝ RealRadialL2) (hm : HasSum m r) (hn : ∀ i,0≤m i) :
    (∀ j,HasSum (fun i => m i*⟪B i,C j⟫_ℝ^2) (means B m (C j))) ∧
    HasSum (fun j => means B m (C j)) r := by
  let U := fun p : β×α => m p.1*⟪B p.1,C p.2⟫_ℝ^2
  have he (i) : HasSum (fun j => U (i,j)) (m i) := by
    have e := (sq_sum C (B i)).mul_left (m i)
    rw [B.orthonormal.norm_eq_one,one_pow,mul_one] at e
    exact e.congr_fun fun j => by dsimp only [U];rw [real_inner_comm]
  have hs : Summable U := (summable_prod_of_nonneg (fun p => mul_nonneg (hn _) (sq_nonneg _))).mpr
    ⟨fun i => (he i).summable,hm.summable.congr fun i => (he i).tsum_eq.symm⟩
  have ht : HasSum U r := by
    rw [←hm.tsum_eq]
    convert hs.hasSum using 1
    rw [hs.tsum_prod]
    exact tsum_congr fun i => (he i).tsum_eq.symm
  have hj (j) : HasSum (fun i => m i*⟪B i,C j⟫_ℝ^2) (means B m (C j)) :=
    (hs.prod_symm.prod_factor j).hasSum
  exact ⟨hj,((Equiv.prodComm α β).hasSum_iff.mpr ht).prod_fiberwise hj⟩

theorem column_sum (b d : ℝ) (C : HilbertBasis α ℝ RealRadialL2) :
    ∃ M : ℝ, HasSum (fun i => ‖delta b d (C i)‖^2) M ∧ M≤(F b-F d)^2 := by
  obtain ⟨β,D,L,hD⟩ := delta_basis b d
  have hs := (delta_sum b d D L hD).2
  have hl (j) : |L j| ≤ |F b-F d| :=
    hs.summable.le_tsum j (fun i _ => abs_nonneg _) |>.trans_eq hs.tsum_eq
  have hu (j) : L j^2 ≤ |F b-F d| * |L j| := by
    rw [←sq_abs,sq]
    exact mul_le_mul_of_nonneg_right (hl j) (abs_nonneg _)
  have hr := hs.mul_left |F b-F d|
  have hm := hr.summable.of_nonneg_of_le (fun i => sq_nonneg _) hu
  refine ⟨_,?_,(hasSum_le hu hm.hasSum hr).trans_eq (by rw [←sq,sq_abs])⟩
  refine (rows D _ C hm.hasSum (fun _ => sq_nonneg _)).2.congr_fun fun i => ?_
  rw [←(sq_sum D (delta b d (C i))).tsum_eq,means]
  apply tsum_congr
  intro j
  have hy : ⟪D j,delta b d (C i)⟫_ℝ=⟪delta b d (D j),C i⟫_ℝ :=
    ((show (delta b d).toLinearMap.IsSymmetric from
      (symmetric b).sub (symmetric d)) (D j) (C i)).symm
  rw [hy,hD,real_inner_smul_left,mul_pow]

end UV.AxialGreen
