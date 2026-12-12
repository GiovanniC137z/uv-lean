import UV.CliffordWard

noncomputable section
namespace UV.PairPlane
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped RealInnerProductSpace ENNReal Topology ComplexConjugate
variable {d : ℕ} {L t x : ℝ}

open Matrix
abbrev Tensor := Matrix (Fin 4) (Fin 4) ℝ
abbrev V := DiracMomentum
theorem rinner (a b : ℝ) : ⟪a,b⟫ = b*a := rfl

def field (p a : V) : Tensor := Matrix.of fun i j => p i*a j - p j*a i
def bilinear (p q a b : V) := (∑ i, ∑ j, field p a i j * field q b i j)/2

theorem field_pair (p q a b : V) :
    bilinear p q a b = ⟪p,q⟫*⟪a,b⟫ - ⟪q,a⟫*⟪p,b⟫ := by
  simp only [bilinear,field,Matrix.of_apply,PiLp.inner_apply,rinner,Fin.sum_univ_succ]
  ring

def M (p q : V) : Tensor :=
  Matrix.of fun i j => ⟪p,q⟫*(if i=j then 1 else 0) - q i*p j
def basis (i : Fin 4) : V := EuclideanSpace.single i 1

theorem Maxwell_entry (p q : V) (i j : Fin 4) :
    bilinear p q (basis i) (basis j) = M p q i j := by
  simp [field_pair,basis,M,EuclideanSpace.inner_single_right,
    EuclideanSpace.single_apply,eq_comm]

theorem left_null (p q : V) (j : Fin 4) : ∑ i, p i * M p q i j = 0 := by
  simp only [M,Matrix.of_apply,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]
  simp only [PiLp.inner_apply,rinner,Fin.sum_univ_succ]
  ring

theorem transpose_M (p q : V) (i j : Fin 4) : M q p j i = M p q i j := by
  simp [M,real_inner_comm q p,eq_comm,mul_comm]

theorem right_null (p q : V) (i : Fin 4) : ∑ j, M p q i j * q j = 0 := by
  simp_rw [← transpose_M p q i, mul_comm _ (q _)]
  exact left_null q p i

def trans (p : V) : Tensor := Matrix.of fun i j =>
  (if i=j then 1 else 0) - p i*p j/‖p‖^2

theorem projected (p q : V) : trans p * M p q = M p q ∧ M p q * trans q = M p q := by
  constructor
  · ext i j
    have he (k : Fin 4) : p i*p k/‖p‖^2*M p q k j = p i/‖p‖^2*(p k*M p q k j) := by ring
    simp [Matrix.mul_apply,trans,sub_mul,Finset.sum_sub_distrib,he,← Finset.mul_sum,left_null]
  ext i j
  have he (k : Fin 4) : M p q i k*(q k*q j/‖q‖^2) = (M p q i k*q k)*(q j/‖q‖^2) := by ring
  simp [Matrix.mul_apply,trans,mul_sub,Finset.sum_sub_distrib,he,←Finset.sum_mul,right_null]

theorem HS (p q : V) :
    trace (M p q * M q p) = ‖p‖^2*‖q‖^2 + 2*⟪p,q⟫^2 := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    M,Matrix.of_apply,PiLp.inner_apply,rinner,diracMomentum_norm_sq]
  simp (config := {decide := true}) only [Fin.sum_univ_four,ite_true,ite_false]
  ring

def traceDensity (p q : V) (probe K : ℂ) :=
  ‖probe‖^2 * ‖K‖ *
    |trace (trans p * M p q * trans q * M q p * trans p)| /
      (‖p‖^2 * ‖q‖^2 * ‖p‖^2)

theorem density_eq (p q : V) (probe K : ℂ) (hp : p ≠ 0) (hq : q ≠ 0) :
    traceDensity p q probe K =
      ‖probe‖^2 * ‖K‖/‖p‖^2 * (1+2*⟪p,q⟫^2/(‖p‖^2*‖q‖^2)) := by
  rw [traceDensity,(projected p q).1,(projected p q).2,mul_assoc (M p q),
    (projected q p).2,HS,abs_of_nonneg (by positivity)]
  field_simp

theorem bracket_bounds (p q : V) (hp : p ≠ 0) (hq : q ≠ 0) :
    1+2*⟪p,q⟫^2/(‖p‖^2*‖q‖^2) ∈ Icc (1:ℝ) 3 := by
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p q) 2
  rw [sq_abs,mul_pow] at h
  field_simp
  linarith

end UV.PairPlane
