import UV.SwitchedFinishIncrement

/-! A dyadic grid for measuring the small-radius excursions of the neutral path. No cutoff or change of slab length is used. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Gap
open ProbabilityTheory UV.NeutralTipCharge UV.OpticalCurrentCone

def shrink : ℝ := (1/2:ℝ)^(1/3:ℝ)

theorem shrink_pos : 0<shrink := by unfold shrink;positivity
theorem shrink_lt : shrink<1 := rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
theorem shrink_cube : shrink^3=1/2 := by
  rw [shrink,←rpow_mul_natCast (by norm_num)]
  norm_num

def step (T:ℝ) (n:ℕ) := T*(shrink^n)^3
def grid (T:ℝ) (n k:ℕ) := (k:ℝ)*step T n

variable {T:ℝ}

theorem step_pos (ht:0<T) (n:ℕ) : 0<step T n := by
  have := shrink_pos
  unfold step;positivity

theorem step_half (T:ℝ) (n:ℕ) : step T (n+1)=step T n/2 := by
  rw [step,step,pow_succ shrink n,mul_pow,shrink_cube];ring

theorem grid_length (T:ℝ) (n k:ℕ) : grid T n (k+1)-grid T n k=step T n := by
  unfold grid;push_cast;ring

theorem grid_first (T:ℝ) (n:ℕ) : grid T n 0=0 := by simp [grid]
theorem grid_last (T:ℝ) (n:ℕ) : grid T n (2^n)=T := by
  induction n with
  | zero => simp [grid,step]
  | succ n ih =>
    unfold grid at *
    rw [step_half];push_cast;rw [pow_succ]
    rw [show (2:ℝ)^n*2*(step T n/2)=(2:ℝ)^n*step T n by ring]
    simpa using ih

theorem grid_even (T:ℝ) (n k:ℕ) : grid T (n+1) (2*k)=grid T n k := by
  unfold grid;rw [step_half];push_cast;ring

theorem grid_mem (ht:0<T) {n k : ℕ} (hk:k≤2^n) : grid T n k∈Icc 0 T := by
  have h:=step_pos ht n
  refine ⟨by unfold grid;positivity,?_⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) h.le).trans_eq (grid_last T n)

theorem grid_cover {t:ℝ} (hs:t∈Icc 0 T) (n:ℕ) :
    ∃ k:ℕ,k<2^n ∧ t∈Icc (grid T n k) (grid T n (k+1)) := by
  induction n with
  | zero => exact ⟨0,by decide,by simpa [grid,step] using hs⟩
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨k,hk,a,b⟩:=ih
    by_cases h:t≤grid T (n+1) (2*k+1)
    · exact ⟨2*k,by omega,by rwa [grid_even],h⟩
    · exact ⟨2*k+1,by omega,(not_le.mp h).le,by rwa [show 2*k+1+1=2*(k+1) by omega,grid_even]⟩

def edge (n k:ℕ) (p:RadialHistory T) :=
  |p.val (grid T n (k+1))-p.val (grid T n k)|/shrink^n

theorem edge_m (n k:ℕ) : Measurable (edge (T:=T) n k) := by unfold edge;fun_prop
theorem edge_nn (n k:ℕ) (p:RadialHistory T) : 0≤edge n k p := by
  have := shrink_pos;unfold edge;positivity

theorem edge_sq (ht:0<T) (n k:ℕ) (p:RadialHistory T) :
    edge n k p ^2 = (T*(shrink^n))*radialRatio (grid T n k) (grid T n (k+1)) p := by
  have a:=shrink_pos
  rw [edge,div_pow,sq_abs,radialRatio,grid_length,abs_of_pos (step_pos ht n),step]
  field_simp

end Gap

end UV.OpticalMoment
