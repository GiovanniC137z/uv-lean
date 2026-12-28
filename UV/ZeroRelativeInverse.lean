import UV.ZeroMassIdentity
import Mathlib.Analysis.Normed.Operator.Banach

/-! The real Wilson perturbation is skew. The relative operator
has closed and dense range, proved directly from the real part
of the free resolvent. Neither smallness nor a determinant lower
bound is needed to construct the open propagator. -/

noncomputable section
open MeasureTheory Filter UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum Matrix
open scoped Topology ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
namespace UV.RelativeSpectrum

set_option maxHeartbeats 1300000

open scoped NNReal
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {m : ℝ} (hm : 0 < m) {R Y : H →L[ℂ] H} (hR : MassIdentity m R)

def skewReal (Y : H →L[ℂ] H) := ∀ x, (⟪Y x,x⟫).re = 0

def relativeMap (R Y : H →L[ℂ] H) := 1 + Y * R

variable (hY : skewReal Y)

theorem mass_estimate {x y : H} (he : (⟪x,y⟫).re = m * ‖y‖^2) (hp : 0 < m) :
    ‖y‖ ≤ ‖x‖ / m := by
  by_cases hy : y = 0
  · rw [hy,norm_zero]; positivity
  have h : (⟪x,y⟫).re ≤ ‖x‖ * ‖y‖ := re_inner_le_norm (𝕜:=ℂ) _ _
  rw [he,sq,←mul_assoc,mul_le_mul_iff_left₀ (norm_pos_iff.mpr hy)] at h
  exact (le_div_iff₀ hp).mpr (by rwa [mul_comm])

include hY in
theorem skew_cross (x y : H) : (⟪Y x,y⟫).re = -(⟪Y y,x⟫).re := by
  have h := hY (x+y)
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,Complex.add_re,Complex.add_re,
    Complex.add_re,hY x,hY y] at h
  linarith

include hR hY

theorem relative_mass (x : H) :
    (⟪relativeMap R Y x,R x⟫).re = m * ‖R x‖^2 := by
  change (⟪x + Y (R x),R x⟫).re = _
  rw [inner_add_left,Complex.add_re,hR x,hY,add_zero]

include hm

theorem relative_lower (x : H) :
    ‖x‖ ≤ (1 + ‖Y‖ / m) * ‖relativeMap R Y x‖ := by
  have h := mass_estimate (relative_mass hR hY x) hm
  have he : relativeMap R Y x - Y (R x) = x := add_sub_cancel_right ..
  calc
    _ = ‖relativeMap R Y x - Y (R x)‖ := congrArg norm he.symm
    _ ≤ ‖relativeMap R Y x‖ + ‖Y (R x)‖ := norm_sub_le ..
    _ ≤ ‖relativeMap R Y x‖ + ‖Y‖ * (‖relativeMap R Y x‖ / m) :=
      add_le_add le_rfl (Y.le_opNorm_of_le h)
    _ = _ := by ring

theorem relative_dense :
    (LinearMap.range (relativeMap R Y).toLinearMap)ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  change x = 0
  have h (y : H) : ⟪y+Y (R y),x⟫ = 0 := hx _ ⟨y,rfl⟩
  have he (y : H) : (⟪y,x⟫).re = (⟪Y x,R y⟫).re := by
    have ht := congrArg Complex.re (h y)
    rw [inner_add_left,Complex.add_re,skew_cross hY,Complex.zero_re] at ht
    linarith
  have hz : R (Y x) = 0 := by
    have e := he (Y x)
    rw [hY,hR] at e
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e.symm).resolve_left hm.ne'))
  have eq := he x
  rw [mass_kernel hR hz] at eq
  have h₁ : (⟪x,x⟫).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) x
  rw [h₁] at eq
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp eq)

theorem relative_unit [CompleteSpace H] : IsUnit (relativeMap R Y) := by
  let T := relativeMap R Y
  let K : ℝ≥0 := ⟨1+‖Y‖/m,by positivity⟩
  have ht : AntilipschitzWith K T := T.antilipschitz_of_bound (relative_lower hm hR hY)
  have hc : IsClosed (LinearMap.range T.toLinearMap : Set H) :=
    ht.isClosed_range T.uniformContinuous
  have hs : LinearMap.range T.toLinearMap = ⊤ := by
    have hh := Submodule.topologicalClosure_eq_top_iff.mpr (relative_dense hm hR hY)
    apply top_unique
    intro x _
    have hx : x ∈ (LinearMap.range T.toLinearMap).topologicalClosure := by
      rw [show (LinearMap.range T.toLinearMap).topologicalClosure = ⊤ from hh]
      exact Submodule.mem_top
    change x ∈ closure (LinearMap.range T.toLinearMap : Set H) at hx
    rwa [hc.closure_eq] at hx
  exact ⟨(ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr ht.injective) hs).toUnit,rfl⟩

end UV.RelativeSpectrum