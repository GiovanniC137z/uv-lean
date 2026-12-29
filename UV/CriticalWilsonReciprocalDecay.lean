import UV.CriticalWilsonFourierDerivative

/-! All powers of the reciprocal frequency control the Fourier coefficients of every smooth periodic test. Neither a choice of rectangular lattice nor an auxiliary falloff hypothesis is required. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.HeatLinkMaxwell UV.ContinueCurvatureModes UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped RealInnerProductSpace Classical
local notation "V" => OSFourSpace
variable (D:ChordFrame)
namespace Modes
local notation "λD" => HeatLinkMarks.cellVolume D.basis
variable {D} {f:V→ℂ} (h:Smooth D f)

theorem axis_val (i:Fin 4) (v:V):⟪(osAxis i).val,v⟫=v i:=by
  simp [osAxis,EuclideanSpace.inner_single_left]

theorem active (v:V):∃ i:Fin 4,‖v‖≤2*|v i|:=by
  obtain ⟨i,_,m⟩:=Finset.exists_max_image Finset.univ (fun i=>|v i|) Finset.univ_nonempty
  refine ⟨i,le_of_sq_le_sq ?_ (by positivity)⟩
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs]
  apply (Finset.sum_le_sum (fun j hj=>pow_le_pow_left₀ (abs_nonneg _) (m j hj) 2)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

include h in
theorem Smooth.decay (n:ℕ):
    ∃ C:ℝ,0≤C ∧ ∀ k:TorusMode,‖D.mom k‖^n*‖coeff D f k‖≤C:=by
  choose M m b using fun i=>h.uniform (osAxis i).val n
  refine ⟨2^n*∑ i,M i,mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _=>m i)),fun k=>?_⟩
  obtain ⟨i,p⟩:=active (D.mom k)
  have r:=b i k
  rw [axis_val] at r
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) p n) (norm_nonneg _)).trans
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (r.trans
    (Finset.single_le_sum (f:=M) (fun j _=>m j) (Finset.mem_univ i))) (by positivity)

theorem quadrature_norm_le (k:MeanZeroMode) (a:Bool):‖quadrature k a‖≤1:=by
  have e:√(2:ℝ)≤2:=by norm_num [Real.sqrt_le_iff]
  unfold quadrature
  split_ifs <;> simp [Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)] <;> linarith

end Modes
end UV.CriticalWilson
