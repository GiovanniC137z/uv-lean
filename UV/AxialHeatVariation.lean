import UV.AxialSpectralRows

/-! Control the full heat trace variation using two different bases and an explicit trace-class error. -/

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


def meanHeat (B : Channel b) (t : ℝ) := means B.basis (fun i => psi t (B.eigenvalue i))
def change (b d : ℝ) (x : RealRadialL2) := ⟪x,delta b d x⟫_ℝ

theorem heat_columns (B : Channel b) (ht : 0<t) (C : HilbertBasis α ℝ RealRadialL2) :
    (∀ j,HasSum (fun i => psi t (B.eigenvalue i)*⟪B.basis i,C j⟫_ℝ^2) (meanHeat B t (C j))) ∧
    HasSum (fun j => meanHeat B t (C j)) (H t b) :=
  rows _ _ C (heat_sum B ht) fun _ => (exp_pos _).le

theorem heat_column_bound (B : Channel b) (A : Channel d) (ht : 0<t) (i : A.index) :
    meanHeat B t (A.basis i)-psi t (A.eigenvalue i) ≤
    slope t (A.eigenvalue i)*change b d (A.basis i)+bendBudget t* ‖delta b d (A.basis i)‖^2 := by
  let x := A.basis i
  let s := A.eigenvalue i
  let q := fun j => ⟪B.basis j,x⟫_ℝ^2
  have hs : HasSum q 1 := by
    simpa [q,x,A.basis.orthonormal.norm_eq_one] using sq_sum B.basis x
  have he (j) : ⟪B.basis j,delta b d x⟫_ℝ=(B.eigenvalue j-s)*⟪B.basis j,x⟫_ℝ := by
    have hy : ⟪B.basis j,shiftedGreen b x⟫_ℝ=⟪shiftedGreen b (B.basis j),x⟫_ℝ :=
      ((symmetric b) _ _).symm
    rw [delta,ContinuousLinearMap.sub_apply,inner_sub_right,hy,B.eigenvector,
      real_inner_smul_left,show shiftedGreen d x=s • x from A.eigenvector i,real_inner_smul_right,sub_mul]
  have hc : HasSum (fun j => (B.eigenvalue j-s)*q j) (change b d x) := by
    apply (B.basis.hasSum_inner_mul_inner x (delta b d x)).congr_fun
    intro j
    rw [he,real_inner_comm (B.basis j) x]
    unfold q
    ring
  have hn : HasSum (fun j => (B.eigenvalue j-s)^2*q j) (‖delta b d x‖^2) := by
    apply (sq_sum B.basis (delta b d x)).congr_fun
    intro j
    rw [he,mul_pow]
  have hw := (heat_columns B ht A.basis).1 i
  have hu := hs.mul_left (psi t s)
  rw [mul_one] at hu
  refine hasSum_le ?_ (hw.sub hu) ((hc.mul_left (slope t s)).add (hn.mul_left (bendBudget t)))
  intro j
  have h := (le_abs_self _).trans (heat_taylor ht (eigen_pos A i) (eigen_pos B j))
  have hh := mul_le_mul_of_nonneg_right h (sq_nonneg ⟪B.basis j,x⟫_ℝ)
  dsimp only [q,s,x] at *
  linarith only [hh]

end UV.AxialGreen
