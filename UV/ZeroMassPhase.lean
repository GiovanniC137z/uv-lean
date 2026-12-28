import UV.ZeroMassFunctional
import UV.ZeroMassExtend
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! Regularize the translation character only by the spectral coordinate of the bounded inverse. At each nonzero spectral point z the mass is 1/√‖z‖. The inverse has dense range, so extension determines the true unitary uniquely. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ComplexConjugate InnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {gap : ℝ} (D : Massive E gap)

def value (z : ℂ) := (Real.sqrt ‖z‖)⁻¹

def charM (t : ℝ) (z : ℂ) := Complex.exp (((t*value z:ℝ):ℂ) * Complex.I)

def damp (t : ℝ) (z : ℂ) := z * charM t z

theorem char_norm (t : ℝ) (z : ℂ) : ‖charM t z‖=1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem damp_norm (t : ℝ) (z : ℂ) : ‖damp t z‖=‖z‖ := by
  rw [damp,norm_mul,char_norm,mul_one]

theorem damp_add (a b : ℝ) (z : ℂ) :
    damp a z * damp b z = damp (a+b) z * z := by
  simp only [damp,charM,add_mul,Complex.ofReal_add,Complex.exp_add]
  ring

theorem damp_cont : Continuous (fun p : ℝ × ℂ => damp p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨a,z⟩
  by_cases hz : z=0
  · subst z
    rw [ContinuousAt]
    change Tendsto _ _ (𝓝 (damp a 0))
    rw [show damp a 0=0 by rw [damp,zero_mul]]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [damp_norm]
    simpa using (continuous_snd.norm.tendsto (a,(0:ℂ)))
  · have h : Real.sqrt ‖(a,z).2‖ ≠ 0 := (Real.sqrt_pos.mpr (norm_pos_iff.mpr hz)).ne'
    unfold damp charM value
    have hv : ContinuousAt (fun p : ℝ × ℂ => (Real.sqrt ‖p.2‖)⁻¹) (a,z) :=
      continuous_snd.norm.sqrt.continuousAt.inv₀ h
    exact continuous_snd.continuousAt.mul (Complex.continuous_exp.continuousAt.comp
      ((Complex.continuous_ofReal.continuousAt.comp
        (continuous_fst.continuousAt.mul hv)).mul continuousAt_const))

theorem damp_each (t : ℝ) : Continuous (damp t) :=
  damp_cont.comp (continuous_const.prodMk continuous_id)

def Massive.folded (t : ℝ) := cfc (damp t) D.base

theorem Massive.folded_norm (t : ℝ) (x : E) :
    ‖D.folded t x‖ = ‖D.base x‖ := by
  have h : star (D.folded t) * D.folded t = star D.base * D.base := by
    unfold folded
    rw [←cfc_star,←cfc_mul _ _ _ (damp_each t).star.continuousOn (damp_each t).continuousOn]
    have he (z : ℂ) : star (damp t z)*damp t z = star z*z := by
      rw [Complex.star_def,mul_comm,Complex.mul_conj,
        mul_comm (conj z),Complex.mul_conj,Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq,damp_norm]
    have hn := D.base_star.isStarNormal
    simp_rw [he]
    rw [cfc_mul (fun z : ℂ => star z) (fun z => z),cfc_star_id (R:=ℂ) _ hn,cfc_id' ℂ _ hn]
  have he := DFunLike.congr_fun h x
  have hh : ‖D.folded t x‖^2 = ‖D.base x‖^2 := by
    rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right,
      ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right D.base]
    exact congrArg (fun y => (⟪x,y⟫_ℂ).re) he
  nlinarith [norm_nonneg (D.folded t x),norm_nonneg (D.base x)]

end UV.MassShell