import UV.CTRootedPosition
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Vacuum boundary condition in each charged momentum fibre.
Positive energies propagate to future Euclidean carrier time. Filled
negative energies propagate backwards with the fermion minus sign.
The resulting Fourier transform is the inverse used in the rooted
determinant, for every mass-gapped graded Hamiltonian. -/

noncomputable section
open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator

namespace UV.SectorPlane

def ctCarrierWave (ξ t : ℝ) : ℂ := Complex.exp (-(Complex.I*ξ)*t)

def ctVacuumBand (E : ℝ) : ℝ → ℂ :=
  if 0 < E then (Ioi (0:ℝ)).indicator (fun t => Complex.exp (-(E:ℂ)*t))
  else (Iic (0:ℝ)).indicator (fun t => -Complex.exp (-(E:ℂ)*t))

theorem ct_vacuum_band_transform {E : ℝ} (hE : E ≠ 0) (ξ : ℝ) :
    Integrable (fun t => ctCarrierWave ξ t * ctVacuumBand E t) ∧
      (∫ t, ctCarrierWave ξ t * ctVacuumBand E t) = (Complex.I*ξ + E)⁻¹ := by
  let z := -(Complex.I*ξ + E)
  have h (t : ℝ) : ctCarrierWave ξ t * Complex.exp (-(E:ℂ)*t) = Complex.exp (z*t) := by
    rw [ctCarrierWave,←Complex.exp_add]
    congr 1
    unfold z
    ring
  by_cases hpos : 0 < E
  · have hz : z.re < 0 := by simpa [z] using hpos
    have he : (fun t => ctCarrierWave ξ t * ctVacuumBand E t) =
        (Ioi (0:ℝ)).indicator (fun t => Complex.exp (z*t)) := by
      funext t
      by_cases ht : t ∈ Ioi (0:ℝ) <;> simp only [ctVacuumBand,if_pos hpos,indicator_of_mem,
        indicator_of_notMem,ht,not_false_eq_true,mul_zero,h]
    rw [he,integrable_indicator_iff measurableSet_Ioi,integral_indicator measurableSet_Ioi]
    refine ⟨integrableOn_exp_mul_complex_Ioi hz 0,?_⟩
    rw [integral_exp_mul_complex_Ioi hz]
    simp only [z,Complex.ofReal_zero,mul_zero,Complex.exp_zero,neg_div_neg_eq,one_div]
  · have hz : 0 < z.re := by simpa [z] using lt_of_le_of_ne (le_of_not_gt hpos) hE
    have he : (fun t => ctCarrierWave ξ t * ctVacuumBand E t) =
        (Iic (0:ℝ)).indicator (fun t => -Complex.exp (z*t)) := by
      funext t
      by_cases ht : t ∈ Iic (0:ℝ) <;> simp only [ctVacuumBand,if_neg hpos,indicator_of_mem,
        indicator_of_notMem,ht,not_false_eq_true,mul_zero,mul_neg,h]
    rw [he,integrable_indicator_iff measurableSet_Iic,integral_indicator measurableSet_Iic]
    refine ⟨(integrableOn_exp_mul_complex_Iic hz 0).neg,?_⟩
    rw [integral_neg,integral_exp_mul_complex_Iic hz]
    simp only [z,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_div,inv_neg,neg_neg]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

namespace GradedHopping

theorem vacuum_gap (A : GradedHopping ι) {m : ℝ} (hm : 0 < m) (j : ι) :
    m ≤ |(A.hamiltonian_hermitian m).eigenvalues j| := by
  let h := A.hamiltonian_hermitian m
  let v := h.eigenvectorBasis j
  have hv : ‖v‖ = 1 := h.eigenvectorBasis.orthonormal.1 j
  have he : Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) (A.symbol m 0) v = h.eigenvalues j • v := by
    simp only [symbol,Complex.ofReal_zero,mul_zero,zero_smul,zero_add]
    apply WithLp.ofLp_injective
    exact h.mulVec_eigenvectorBasis j
  have hn := A.carrier_norm_square m 0 v
  rw [he,norm_smul,Real.norm_eq_abs,hv,mul_one] at hn
  change m ≤ |h.eigenvalues j|
  nlinarith [sq_nonneg ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) A.hop v‖,abs_nonneg (h.eigenvalues j)]

def vacuumLift (A : GradedHopping ι) (m : ℝ) : (ι → ℂ) →L[ℂ] Mat :=
  let U : Mat := (A.hamiltonian_hermitian m).eigenvectorUnitary
  let D := (Matrix.diagonalLinearMap ι ℂ ℂ).toContinuousLinearMap
  ((ContinuousLinearMap.mul ℂ Mat).flip (star U)).comp (((ContinuousLinearMap.mul ℂ Mat) U).comp D)

theorem vacuumLift_apply (A : GradedHopping ι) (m : ℝ) (f : ι → ℂ) :
    A.vacuumLift m f =
      let U : Mat := (A.hamiltonian_hermitian m).eigenvectorUnitary
      U * Matrix.diagonal f * star U := rfl

theorem vacuumLift_mul (A : GradedHopping ι) (m : ℝ) (f g : ι → ℂ) :
    A.vacuumLift m f * A.vacuumLift m g = A.vacuumLift m (fun i => f i*g i) := by
  let U : Mat := (A.hamiltonian_hermitian m).eigenvectorUnitary
  have hu : star U * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (A.hamiltonian_hermitian m).eigenvectorUnitary.2
  change U * Matrix.diagonal f * star U * (U * Matrix.diagonal g * star U) = U * Matrix.diagonal _ * star U
  rw [← mul_assoc,← mul_assoc, mul_assoc (U * Matrix.diagonal f),hu,mul_one,
    mul_assoc U,diagonal_mul_diagonal]

theorem vacuumLift_one (A : GradedHopping ι) (m : ℝ) :
    A.vacuumLift m (fun _ => 1) = 1 := by
  let U : Mat := (A.hamiltonian_hermitian m).eigenvectorUnitary
  change U * Matrix.diagonal (fun _ => 1) * star U = 1
  simpa using (show U * star U = 1 from
    Matrix.mem_unitaryGroup_iff.mp (A.hamiltonian_hermitian m).eigenvectorUnitary.2)

theorem vacuum_symbol (A : GradedHopping ι) (m ξ : ℝ) :
    A.symbol m ξ = A.vacuumLift m (fun i => Complex.I*ξ + (A.hamiltonian_hermitian m).eigenvalues i) := by
  let h := A.hamiltonian_hermitian m
  let f := fun i => (h.eigenvalues i:ℂ)
  have hs : A.hamiltonian m = A.vacuumLift m f := h.spectral_theorem
  have he : (fun i => Complex.I*ξ + (A.hamiltonian_hermitian m).eigenvalues i) =
      (Complex.I*ξ) • (fun _ => (1:ℂ)) + f := by
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_one,f]
  rw [he]
  rw [map_add,map_smul,A.vacuumLift_one,←hs]
  rfl

def vacuumPropagator (A : GradedHopping ι) (m t : ℝ) : Mat :=
  A.vacuumLift m (fun i => ctVacuumBand ((A.hamiltonian_hermitian m).eigenvalues i) t)

theorem vacuum_fourier (A : GradedHopping ι) {m : ℝ} (hm : 0 < m) (ξ : ℝ) :
    Integrable (fun t => ctCarrierWave ξ t • A.vacuumPropagator m t) ∧
    (∫ t, ctCarrierWave ξ t • A.vacuumPropagator m t) = A.resolvent m ξ := by
  let e := (A.hamiltonian_hermitian m).eigenvalues
  have hn (j) : e j ≠ 0 := abs_pos.mp (hm.trans_le (A.vacuum_gap hm j))
  let F := fun t j => ctCarrierWave ξ t * ctVacuumBand (e j) t
  have hF : Integrable F := integrable_pi_iff.mpr fun i => (ct_vacuum_band_transform (hn i) ξ).1
  have he : (fun t => ctCarrierWave ξ t • A.vacuumPropagator m t) =
      fun t => A.vacuumLift m (F t) := by
    funext t
    rw [vacuumPropagator,←map_smul]
    rfl
  rw [he]
  refine ⟨(A.vacuumLift m).integrable_comp hF,?_⟩
  rw [(A.vacuumLift m).integral_comp_comm hF,resolvent]
  symm
  apply Matrix.inv_eq_right_inv
  rw [A.vacuum_symbol,A.vacuumLift_mul]
  have hi (i) : (∫ t, F t) i = (Complex.I*ξ + e i)⁻¹ := by
    rw [eval_integral (integrable_pi_iff.mp hF)]
    exact (ct_vacuum_band_transform (hn i) ξ).2
  have hn' (i) : Complex.I*ξ + e i ≠ 0 := by
    intro hz
    have h := congrArg Complex.re hz
    exact hn i (by simpa using h)
  simp only [hi,show (A.hamiltonian_hermitian m).eigenvalues = e from rfl,fun i => mul_inv_cancel₀ (hn' i)]
  exact A.vacuumLift_one _

end GradedHopping
end UV.SectorPlane
