import UV.ZeroKuboVacToneSum
import UV.ZeroKuboVacSynthesis
import UV.ZeroKuboVacTotals

/-! The three physical unit axes are projected perpendicular to each nonzero lattice momentum. The scalar channel is independent and has the zero-mean Gauss multiplier. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


open Submodule
open scoped NNReal

def axis (l : Fin 3) : UnitVector Spatial :=
  ⟨EuclideanSpace.single l 1,by simp⟩
def projection (R : ℝ) (k : Mode) : Spatial →L[ℝ] Spatial :=
  (ℝ ∙ p R k)ᗮ.starProjection
def polarization (R : ℝ) (k : Mode) (l : Fin 3) := projection R k (axis l).val
def beam (R a : ℝ) (k : Mode) (l : Fin 3) : Spatial →L[ℝ] ℝ :=
  gain R a k • innerSL ℝ (polarization R k l)

theorem projected (R : ℝ) (k : Mode) (l : Fin 3) :
    ⟪p R k,polarization R k l⟫=0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    (Submodule.starProjection_apply_mem _ _)

theorem polarization_norm (R : ℝ) (k : Mode) (l : Fin 3) :
    ‖polarization R k l‖ ≤ 1 :=
  ((projection R k).le_opNorm (axis l).val).trans (by
    rw [(axis l).property,mul_one]
    exact (ℝ ∙ p R k)ᗮ.starProjection_norm_le)

theorem beam_le {a : ℝ} (ha : 0<a) (R : ℝ) (k : Mode) (l : Fin 3) (z : Spatial) :
    |beam R a k l z| ≤ ‖z‖ := by
  simp only [beam,ContinuousLinearMap.smul_apply,innerSL_apply,smul_eq_mul,abs_mul]
  rw [abs_of_pos (show 0<gain R a k from exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (gain_le ha k)).trans
    ((abs_real_inner_le_norm ..).trans (mul_le_of_le_one_left (norm_nonneg _) (polarization_norm ..)))

abbrev Ray := Bool × Fin 3
def ray (d : Ray) : Port := (d.1,some d.2)
def scalar (r : Bool) : Port := (r,none)

variable {s : Finset Mode} {n : Finset Tone} {R : ℝ}
    (hr : 0<R) (a : ℝ) (Y : Coords s n)

def scalarLine (R a : ℝ) (Y : Coords s n) (r : Bool) (y : TwoBandPoint) :=
  unitMass R * ∑ i : s,potential Y i (scalar r) y.1 *
    part r (harmonic R i y.2*(gain R a i /freq R i:ℝ))

def vectorLine (hr : 0<R) (a : ℝ) (Y : Coords s n) (d : Ray) (y : TwoBandPoint) :
    Spatial →L[ℝ] ℝ :=
  unitMass R • ∑ i : s,
    (response (freq_pos hr i) (signal Y i (ray d)) y.1 *
      part d.1 (harmonic R i y.2)) • beam R a i d.2

def φ (R a : ℝ) (Y : Coords s n) (y : TwoBandPoint) := ∑ r,scalarLine R a Y r y
def A (hr : 0<R) (a : ℝ) (Y : Coords s n) (y : TwoBandPoint) := ∑ d,vectorLine hr a Y d y

theorem scalar_cont (R : ℝ) (r : Bool) : Continuous (scalarLine R a Y r) := by
  unfold scalarLine
  have hp (i) := potential_cont Y i (scalar r)
  have ht (i) := harmonic_cont R i
  fun_prop

theorem vector_cont (d : Ray) : Continuous (vectorLine hr a Y d) := by
  unfold vectorLine
  have hp (i) := response_cont (freq_pos hr (i:s)) (signal Y i (ray d))
  have ht (i) := harmonic_cont R i
  fun_prop

theorem φ_cont (R : ℝ) : Continuous (φ R a Y) :=
  continuous_finset_sum _ fun r _ => scalar_cont a Y R r
theorem A_cont : Continuous (A hr a Y) :=
  continuous_finset_sum _ fun d _ => vector_cont hr a Y d

theorem A_period (t : ℝ) (m : ℤ × ℤ × ℤ) (x : Spatial) :
    A hr a Y (t,x+wind R m)=A hr a Y (t,x) := by
  simp only [A,vectorLine,harmonic_shift hr]

include hr in
theorem φ_period (t : ℝ) (m : ℤ × ℤ × ℤ) (x : Spatial) :
    φ R a Y (t,x+wind R m)=φ R a Y (t,x) := by
  simp only [φ,scalarLine,harmonic_shift hr]

end UV.SlabPhoton.Vacuum
