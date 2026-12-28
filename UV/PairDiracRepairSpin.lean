import UV.PairDiracRepairShift
import UV.ContinueRepairResultTransfer

/-! Exact spin blocks before taking the carrier inverse. The scalar c and the spatial hop are the components of a Clifford coefficient vector, not the components of a sector momentum. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

abbrev Spin := DiracMatrix
def beta : Spin := diracSlash massAxis
def hole : Spin := projector massAxis
def particle : Spin := 1 - hole
def slabVector (x : K) : DiracMomentum := WithLp.toLp 2 (Fin.cons 0 (fun i : Fin 3 => x i))
def alpha (x : K) : Spin := diracSlash (slabVector x)

theorem clifford_norm (p : DiracMomentum) : ‖diracSlash p‖ = ‖p‖ := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (diracSlash p)
  rw [slash_adjoint,diracSlash_sq,norm_smul,norm_one,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)] at h
  nlinarith [norm_nonneg (diracSlash p),norm_nonneg p]

theorem beta_norm : ‖beta‖ = 1 := by simp [beta,clifford_norm,massAxis]
theorem beta_sq : beta * beta = 1 := by simp [beta,diracSlash_sq,massAxis]

theorem alpha_norm (x : K) : ‖alpha x‖=‖x‖ := by
  rw [alpha,clifford_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,EuclideanSpace.norm_sq_eq]
  simp [slabVector]

theorem flip (x : K) : beta*alpha x + alpha x*beta = 0 := by
  rw [beta,alpha,wilson_slash_anticommutator]
  simp [massAxis,slabVector,PiLp.inner_apply]

theorem decouple {τ : ℝ} (hτ : 0<τ) (m g : ℝ) (k : K) :
    repairHamiltonian m τ g k = (diagonal m τ k:ℂ) • beta + alpha (vhop g τ k) := by
  have he : repairCliffordCoefficients m τ g k =
      diagonal m τ k • massAxis + slabVector (vhop g τ k) := by
    rw [vhop_apply hτ]
    ext i
    cases i using Fin.cases with
    | zero => simp [repairCliffordCoefficients,massAxis,slabVector]
    | succ i => simp [repairCliffordCoefficients,massAxis,slabVector]
  rw [repairHamiltonian,he,diracSlash_add,diracSlash_real_smul,beta,alpha]

theorem spin_pair : particle + hole = 1 := sub_add_cancel _ _
theorem hole_expr : hole = (1/2:ℂ) • (1-beta) := rfl
theorem particle_expr : particle = (1/2:ℂ) • (1+beta) := by
  rw [particle,hole_expr]
  module

theorem hole_sq : hole * hole = hole := projector_idempotent _ (by simp [massAxis])
theorem particle_sq : particle * particle = particle := by
  rw [particle,sub_mul,one_mul,mul_sub,mul_one,hole_sq]
  abel

theorem hole_particle : hole * particle = 0 := by rw [particle,mul_sub,mul_one,hole_sq,sub_self]
theorem particle_hole : particle * hole = 0 := by rw [particle,sub_mul,one_mul,hole_sq,sub_self]

theorem hole_norm : ‖hole‖ ≤ 1 := by
  rw [hole_expr,norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)).trans ?_
  norm_num [beta_norm]

theorem particle_norm : ‖particle‖ ≤ 1 := by
  rw [particle_expr,norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
  norm_num [beta_norm]

theorem opposite (m τ g : ℝ) (k : K) :
    repairHamiltonian m τ g k * particle - hole * repairHamiltonian m τ g k =
      (diagonal m τ k:ℂ) • (1:Spin) := by
  have hInner : ⟪massAxis,repairCliffordCoefficients m τ g k⟫ = diagonal m τ k := by
    simp [massAxis,repairCliffordCoefficients,PiLp.inner_apply]
  have h := wilson_slash_anticommutator massAxis (repairCliffordCoefficients m τ g k)
  rw [hInner] at h
  rw [particle_expr,hole_expr,repairHamiltonian,beta,mul_smul_comm,
    smul_mul_assoc,mul_add,sub_mul,one_mul,mul_one]
  rw [show ((diagonal m τ k:ℝ):ℂ) • (1:Spin) =
    (1/2:ℂ) • (((2*diagonal m τ k:ℝ):ℂ) • (1:Spin)) by push_cast; module,←h]
  module

end UV.FixedShell
