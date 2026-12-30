import UV.TorBubbleMatrix
import UV.ChargedDirichletReadout
import UV.CompletionDiracParentNormalization

/-! The same normal readout occurs at both ends of the induced
vector coupling. The full hidden determinant is retained until the
free division. No inverse of the interacting carrier is assumed. -/
noncomputable section
open Matrix Real Filter UV.ChargedDirichlet
open scoped Topology Matrix
namespace UV.SoftMass.Vertex
open Torus

variable {K : Type} [Fintype K] [DecidableEq K]

abbrev Carrier (K : Type) := Matrix (K × Fin 4) (K × Fin 4) ℂ
def D (p : K → DiracMomentum) (m : ℝ) := localSpin fun a => freeDiracSymbol m (p a)
def P (p : K → DiracMomentum) (L : ℝ) : Carrier K :=
  Matrix.diagonal fun a => (exp (-L*‖p a.1‖):ℂ)
def induced (p : K → DiracMomentum) (L m e : ℝ) (A : Carrier K) :=
  D p m + (Complex.I*e) • (P p L*A*P p L)

omit [Fintype K] in
theorem P_star (p : K → DiracMomentum) (L : ℝ) : (P p L)ᴴ = P p L := by
  rw [P,diagonal_conjTranspose]
  congr 1
  funext i
  simp only [Pi.star_apply,Complex.star_def,Complex.conj_ofReal]

omit [Fintype K] in
theorem P_lattice (u : K → EuclideanLattice.Index 4) (L : ℝ) :
    P (fun a => EuclideanLattice.gridPoint 1 (u a)) L =
      normalReadout (fun a : K × Fin 4 => u a.1) L := by
  have h (k : EuclideanLattice.Index 4) :
      ‖EuclideanLattice.gridPoint 1 k‖ = RevisionCurvatureDeterminant.latticeFrequency k := by
    rw [← Real.sqrt_sq (norm_nonneg _),EuclideanSpace.norm_sq_eq]
    simp [RevisionCurvatureDeterminant.latticeFrequency,EuclideanLattice.gridPoint]
  simp only [P,h,normalReadout]

theorem P_pack (p : K → DiracMomentum) (L : ℝ) (A : K → K → DiracMatrix) :
    P p L * pack A * P p L =
    pack fun a b => (exp (-L*(‖p a‖+‖p b‖)):ℂ) • A a b := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [P,mul_diagonal,diagonal_mul,pack,of_apply,smul_apply,smul_eq_mul,
    mul_add,exp_add,Complex.ofReal_mul]
  ring

variable {N : Type} [Fintype N] [DecidableEq N]

theorem induced_at_readout (H : Matrix N N ℂ) (J : Matrix N (K × Fin 4) ℂ)
    (C : Matrix (K × Fin 4) N ℂ) (p : K → DiracMomentum)
    (L m e : ℝ) (A : Carrier K) (hh : IsUnit H.det) (hp : C * H⁻¹ * J = P p L) :
    let B := Cᴴ * ((Complex.I*e) • A) * C
    D p m - fromCols 0 (-Jᴴ) * (hidden H B)⁻¹ * fromRows 0 (-J) = induced p L m e A ∧
    (fromBlocks (D p m) (fromCols 0 (-Jᴴ)) (fromRows 0 (-J)) (hidden H B)).det =
      ((-1:ℂ)^Fintype.card N * (Complex.normSq H.det:ℂ)) * (induced p L m e A).det := by
  dsimp only
  rw [induced_boundary H J C _ _ hh,parent_determinant H J C _ _ hh]
  simp only [hp,P_star,mul_smul_comm,smul_mul_assoc,induced,and_self]

theorem induced_limit {M : ℕ → Type} [∀ t,Fintype (M t)] [∀ t,DecidableEq (M t)]
    (H : ∀ t,Matrix (M t) (M t) ℂ) (J : ∀ t,Matrix (M t) (K × Fin 4) ℂ)
    (C : ∀ t,Matrix (K × Fin 4) (M t) ℂ) (p : K → DiracMomentum)
    (L m e : ℝ) (A : Carrier K) (hh : ∀ t,IsUnit (H t).det)
    (hp : Tendsto (fun t => C t * (H t)⁻¹ * J t) atTop (𝓝 (P p L))) :
    Tendsto (fun t => D p m - fromCols 0 (-(J t)ᴴ) *
      (hidden (H t) ((C t)ᴴ*((Complex.I*e) • A)*C t))⁻¹ * fromRows 0 (-J t)) atTop
        (𝓝 (induced p L m e A)) := by
  simpa only [P_star,mul_smul_comm,smul_mul_assoc,induced] using
    regulator_limit H J C ((Complex.I*e) • A) (D p m) (P p L) hh hp

end UV.SoftMass.Vertex
