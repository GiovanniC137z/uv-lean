import UV.WilsonSmoothChart

/-! Each matrix entry uses the same four spinor generators. The lower
pairing is the literal real selected supertrace of the commutators. -/
noncomputable section
namespace UV.WilsonCharge.Chart
open Matrix Finset UV.DiracArrow UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
open scoped ComplexConjugate Kronecker

variable {K : Type} [Fintype K] [DecidableEq K]
variable (mode : K→TorusMode) (m w g : ℝ) (h : Fin 4→ℝ) (U : Fin 4→Mat K)

def density (k l : K) (z : Copy) :=
  curvatureDensity (transport mode U z k l • (1 : DiracMatrix))
    (normalCoverGamma5 * spin m w g h z)
    (fun a => barVector (K×Fin 4) (k,a)) (fun b => columnVector (K×Fin 4) (l,b))

def action :=
  ∑ k,∑ l,∑ z, ownerRealPart (K×Fin 4) (density mode m w g h U k l z)

theorem density_sum (k l : K) :
    ∑ z,density mode m w g h U k l z =
      spinCopyDensity (ownerGamma5 K * swapBlock (flatBlock mode m w g h U)) k l := by
  rw [←swap_gamma,swapBlock,swapBlock,submatrix_mul_equiv]
  simp only [spinCopyDensity,density,curvature_density_eq_bilinear,bilinear,
    mul_smul_comm,Matrix.mul_one,Matrix.smul_apply,smul_eq_mul,submatrix_apply,Equiv.prodComm_apply,
    flatBlock,Finset.mul_sum,gamma,←mul_kronecker_mul,Matrix.one_mul,Matrix.sum_apply,
    kroneckerMap_apply,Finset.sum_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro z _
  rw [mul_comm]
  rfl

/-- The real contraction on the shared owner algebra produces the whole
Hermitian curvature form. No new variables have been introduced for the
25 ordered jets or the eight directed hops. -/
theorem real_action :
    action mode m w g h U = quadraticAction (K×Fin 4)
      (ownerGamma5 K * swapBlock (fullSection mode m w g h U)) := by
  rw [←flat_eq_section,←real_spin_copy_sum _ (hermitian_block mode m w g h U)]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  rw [←owner_real_part_sum, density_sum]

theorem charged_action :
    gamma5RowSubstitution (action mode m w g h U) =
      quadraticAction (K×Fin 4) (swapBlock (fullSection mode m w g h U)) := by
  rw [real_action,gamma5_row_action]

theorem bordered_action {J : Type} [Fintype J] [DecidableEq J]
    (R : Matrix J (K×Fin 4) ℂ) (Q : Matrix (K×Fin 4) J ℂ) :
    let D := swapBlock (fullSection mode m w g h U)
    ChargedDirichlet.finiteBerezin (Matrix.fromBlocks (ownerGamma5 K * D) (ownerGamma5 K * Q) (-R) 0) =
      (Matrix.fromBlocks D Q (-R) 0).det := by
  intro D
  exact (gamma5_bordered_berezin D R Q).trans (ChargedDirichlet.finite_berezin_eq_det _)

end UV.WilsonCharge.Chart
