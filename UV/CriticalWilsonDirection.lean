import UV.CriticalWilsonShift

/-! Exact difference quotient for a unit coordinate direction, in the physical reciprocal chart. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks
local notation "V" => OSFourSpace
variable {σ:ℝ} (hs:0<σ)
open scoped RealInnerProductSpace

def step (i:Fin 4) (t:ℝ) := t • (osAxis i).val

theorem step_norm (i:Fin 4) (t:ℝ):‖step i t‖=|t|:=by
  rw [step,norm_smul,(osAxis i).property,mul_one,Real.norm_eq_abs]

theorem phase_step (i:Fin 4) (z:V) (t:ℝ):
    phase z (-step i t)=Complex.exp ((t:ℂ)*(-(z i:ℂ)*Complex.I)):=by
  simp only [step,phase,inner_neg_left,real_inner_smul_left,osAxis,EuclideanSpace.inner_single_left]
  congr 1
  simp
  ring

theorem step_limit (i:Fin 4) (z:V):
    Tendsto (fun t:ℝ => (|t|⁻¹*‖phase z (-step i t)-1‖)^2) (𝓝[≠] 0)
      (𝓝 (‖z i‖^2)):=by
  let c:=-(z i:ℂ)*Complex.I
  have h:=hasDerivAt_iff_tendsto_slope_zero.mp
    ((Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ))).mul_const c).cexp
  simpa [phase_step,norm_smul,c] using h.norm.pow 2


end UV.CriticalWilson
