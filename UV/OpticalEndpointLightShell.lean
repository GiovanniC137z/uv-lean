import UV.OpticalEndpointLightMagnetic
import UV.OpticalEndpointLightSpectrum

/-! The actual interacting transition amplitudes vanish below the free quantum. A zero-frequency contribution is excluded, including transitions inside a degenerate ground space. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)

theorem even_kills {x y:M.D} (a:M.Even x) (b:M.Even y):⟪M.Y x,M.base y⟫=0:=by
  rw [lp.inner_eq_tsum]
  refine (tsum_congr (g:=fun _:ℕ=>(0:ℂ)) fun n=>?_).trans tsum_zero
  by_cases h:n%2=1
  · rw [M.base_at y,b _ h,map_zero,inner_zero_right]
  have p:dec (M.base x) n=0:=by
    rw [dec,M.base_at,a _ (by omega),map_zero,smul_zero]
  have l:inc (M.base x) n=0:=by
    by_cases z:n=0
    · rw [z,inc_zero]
    rw [inc,M.base_at,a _ (by omega),map_zero,smul_zero]
  change ⟪inc (M.base x) n-dec (M.base x) n,_⟫=0
  rw [p,l,sub_zero,inner_zero_left]

variable [CompleteSpace V] [CompleteSpace Z]
abbrev Modes:=M.full.eigen.I
abbrev basis:=M.full.eigen.b
abbrev energy:=M.full.eigen.E
abbrev state (i:M.Modes):M.D:=M.full.lift i
theorem eigen (i:M.Modes):M.Wave (M.energy i) (M.state i):=M.full.test i
theorem basis_val (i:M.Modes):M.base (M.state i)=M.basis i:=M.full.basis i

def freq (μ:ℝ) (i:M.Modes):=M.energy i-μ
def entry (x:M.D) (i:M.Modes):=⟪M.Y x,M.basis i⟫
def intensity (x:M.D) (i:M.Modes):=‖M.entry x i‖^2
def mass (μ:ℝ) (x:M.D) (i:M.Modes):=M.freq μ i/M.k*M.intensity x i

variable {μ:ℝ} {x:M.D} (f:M.Bottom μ) (h:M.Wave μ x)
include f h in
theorem threshold (i:M.Modes) (a:M.freq μ i<M.k):M.entry x i=0:=by
  rw [entry,←M.basis_val]
  exact M.even_kills (M.even_low f h (lt_add_of_pos_right _ M.pos))
    (M.even_low f (M.eigen i) (by unfold freq at a;linarith))

include f h in
theorem mass_nn (i:M.Modes):0≤M.mass μ x i:=by
  by_cases a:M.freq μ i<M.k
  · rw [mass,intensity,M.threshold f h i a,norm_zero]
    simp
  exact mul_nonneg (div_nonneg (M.pos.le.trans (not_lt.mp a)) M.pos.le) (sq_nonneg _)

end Mode

end UV.RadialLight
