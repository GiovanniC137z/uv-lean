import UV.LocalNormalSpectrumAnalysis
import UV.OpticalEndpointOrderedBasis

/-! Real Parseval identities and equality of the two Hilbert–Schmidt sums, including infinite-dimensional spaces and nontrivial kernels. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal SchwartzMap Classical
namespace UV.LocalNormal.Spectrum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
open UV.MovingGauss UV.RootMagneticPhysicalFourier
local notation "S" => Spatial
local notation "R" => (Measure.restrict (volume : Measure ℝ) (Ioi 0))
variable {M t s : ℝ} {h : S → ℝ}

section
variable {P Q I J : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

theorem sum_sq (b : HilbertBasis I ℝ P) (x : P) :
    HasSum (fun i => ⟪x,b i⟫_ℝ^2) (‖x‖^2) := by
  simpa only [real_inner_self_eq_norm_sq,real_inner_comm x,pow_two]
    using b.hasSum_inner_mul_inner x x

theorem adjoint_sum [CompleteSpace P] [CompleteSpace Q] (A : P →L[ℝ] Q)
    (b : HilbertBasis I ℝ P) (e : HilbertBasis J ℝ Q) {V : ℝ}
    (s : HasSum (fun i => ‖A (b i)‖^2) V) :
    HasSum (fun j => ‖A.adjoint (e j)‖^2) V := by
  let a (i : I) (j : J) := ⟪A (b i),e j⟫_ℝ^2
  have left (i : I) : HasSum (a i) (‖A (b i)‖^2) := sum_sq e _
  have right (j : J) : HasSum (fun i => a i j) (‖A.adjoint (e j)‖^2) := by
    apply (sum_sq b _).congr_fun
    intro i
    rw [ContinuousLinearMap.adjoint_inner_left,real_inner_comm]
  have l : HasSum (fun i => ∑' j, a i j) V := s.congr_fun fun i => (left i).tsum_eq
  have p : Summable (Function.uncurry a) :=
    (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
      ⟨fun i => (left i).summable,l.summable⟩
  have r : Summable (fun j => ∑' i, a i j) := p.prod_symm.prod
  rw [←l.tsum_eq,←Summable.tsum_comm p]
  exact r.hasSum.congr_fun fun j => (right j).tsum_eq.symm
end

theorem countable_state {I : Type} (b : HilbertBasis I ℝ Space) : Countable I := by
  letI := countable_space
  exact OpticalMoment.SlabOrder.real_basis_countable b

theorem countable_region (D : Region) {J : Type} (b : HilbertBasis J ℝ (Samples D)) :
    Countable J := by
  letI := countable_samples D
  exact OpticalMoment.SlabOrder.real_basis_countable b

end UV.LocalNormal.Spectrum
