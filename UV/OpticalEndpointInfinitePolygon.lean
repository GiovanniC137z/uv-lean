import UV.OpticalEndpointInfiniteRoot

/-! Telescoping under every spatially constant one-form. The cancellation holds before taking any mixed coefficient, for a genuine closed path in the spatial continuum. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace ContinuousLoop

open scoped RealInnerProductSpace
variable {N : ℕ} (x : ℕ→Spatial)

def step (j : ℕ) := x (j+1)-x j
def chordPoint (j : ℕ) (u : ℝ) := x j+u • step x j

theorem travel (n : ℕ) : (∑ j∈Finset.range n,step x j)=x n-x 0 :=
  Finset.sum_range_sub x n

theorem from_root (j : ℕ) (u : ℝ) :
    chordPoint x j u=x 0+((∑ i∈Finset.range j,step x i)+u • step x j) := by
  rw [travel,chordPoint];abel

def leg (w : UnitVector Spatial) (j : ℕ) : ℂ := (⟪w.val,step x j⟫_ℝ:ℂ)

theorem constant_cancel (w : UnitVector Spatial) (h : x N=x 0) :
    (∑ i∈Finset.range N,leg x w i)=0 := by
  unfold leg
  rw [←Complex.ofReal_sum,←inner_sum,travel,h,sub_self,inner_zero_right,Complex.ofReal_zero]

theorem remove_constants {I : Type} [Fintype I] (w : I→UnitVector Spatial) (h : x N=x 0)
    (A : I→ℕ→ℂ) (b : I→ℂ) :
    (∏ i, ∑ j∈Finset.range N,leg x (w i) j*(A i j-b i)) =
      ∏ i, ∑ j∈Finset.range N,leg x (w i) j*A i j := by
  apply Finset.prod_congr rfl
  intro i _
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,constant_cancel x _ h,zero_mul,sub_zero]

theorem displaced_leg (j : ℕ) (u : ℝ) (w : UnitVector Spatial) :
    (⟪w.val,chordPoint x j u-x 0⟫_ℝ:ℂ) =
    (∑ i∈Finset.range j,leg x w i)+(u:ℂ)*leg x w j := by
  rw [from_root,add_sub_cancel_left,inner_add_right,inner_sum,real_inner_smul_right]
  simp only [leg,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul]

theorem segment_meas (j : ℕ) (k : Spatial) :
    Continuous (fun s=>phase k (chordPoint x j s)) := by
  simp_rw [chordPoint,phase_sum,phase_scale]
  exact continuous_const.mul (UV.opening_fourier_wave_continuous _)

theorem interpolation (k : Spatial) (j : ℕ) (r : ℝ) :
    phase k (x 0 + r • (chordPoint x j 1-x 0)) =
      phase k (x 0) * ∏ i∈Finset.range (j+1),phase k (r • step x i) := by
  rw [chordPoint,one_smul,step,add_sub_cancel,←travel,phase_sum]
  congr 1
  rw [Finset.smul_sum]
  generalize Finset.range (j+1)=S
  induction S using Finset.induction with
  | empty => simp [phase]
  | @insert i S hi ih => rw [Finset.sum_insert hi,phase_sum,Finset.prod_insert hi,ih]

end ContinuousLoop

end UV.OpticalMoment
