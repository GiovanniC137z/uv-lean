import UV.ZeroKuboPeriod
import UV.HeatLinkMaxwellCovariance
import UV.ZeroKuboHaar

/-! Parseval for arbitrary finite sets of real vector-valued Fourier modes with respect to the actual, unnormalized volume. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


local instance : Fact (0<(2:ℝ)*π) := ⟨by positivity⟩
variable {R : ℝ} (hr : 0<R) {I : Type} [Fintype I]
    (k : I → MeanZeroMode) (Z : I → V)

def wave (R : ℝ) (k : I → MeanZeroMode) (Z : I → V) (x : V) :=
  ∑ i,shape R (k i) x • Z i
def vpower (Z : I → V) := ∑ i,‖Z i‖^2

omit [Fintype I] in
theorem shape_product (i j : I) :
    Integrable (fun x => shape R (k i) x*shape R (k j) x) (cellVolume (frame hr)) := by
  apply bounded_int _ ((shape_cont _ _).mul (shape_cont _ _)).aestronglyMeasurable
    (B:=‖realTorusMode (k i)‖*‖realTorusMode (k j)‖)
  intro x
  rw [abs_mul]
  exact mul_le_mul (shape_bound ..) (shape_bound ..) (abs_nonneg _) (norm_nonneg _)

theorem wave_expand (R : ℝ) (x : V) :
    ‖wave R k Z x‖^2 = ∑ i,∑ j,(shape R (k i) x*shape R (k j) x)*⟪Z i,Z j⟫ := by
  rw [←real_inner_self_eq_norm_sq,wave,sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,mul_assoc,mul_left_comm]

theorem wave_integral (hk : Function.Injective k) :
    Integrable (fun x => ‖wave R k Z x‖^2) (cellVolume (frame hr)) ∧
    (∫ x,‖wave R k Z x‖^2 ∂cellVolume (frame hr)) = vol hr*vpower Z := by
  classical
  let f (i j : I) (x : V) := shape R (k i) x*shape R (k j) x*⟪Z i,Z j⟫
  have hi (i j) : Integrable (f i j) (cellVolume (frame hr)) :=
    (shape_product hr k i j).mul_const _
  have hj (i) : Integrable (fun x => ∑ j, f i j x) (cellVolume (frame hr)) :=
    integrable_finset_sum _ fun j _ => hi i j
  simp_rw [wave_expand]
  refine ⟨integrable_finset_sum _ (fun i _ => hj i),?_⟩
  rw [integral_finset_sum _ (fun i _ => hj i),vpower,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => hi i j)]
  simp only [f,integral_mul_const,shape_sq,hk.eq_iff]
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl,mul_one,real_inner_self_eq_norm_sq]
  · intro j _ h
    rw [if_neg (Ne.symm h),mul_zero,zero_mul]
  · simp

end UV.SlabPhoton.Harmonics
