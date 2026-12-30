import UV.CriticalWilsonJointBorder
import UV.CriticalWilsonJointTaylor
import UV.ZeroDetTaylor

/-! The polynomial Taylor circle keeps the unperturbed determinant, independently of the chosen spin compression. No rank estimate on the probe border other than its fixed Hilbert–Schmidt norm is needed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson.Simultaneous

set_option maxHeartbeats 1500000

open UV.WilsonCharge UV.CellSpectrum Matrix
open scoped Matrix.Norms.Frobenius
variable {I J : Type} [DecidableEq I] [Fintype J] [DecidableEq J]
variable (s : Finset I) (a : HSKernel I) (u v : J → ℓ²(I,ℂ))

open UV.SectorPlane Metric
variable {f : ℝ → TraceKernel (I ⊕ J)} {A : ℝ} {D : ℕ → ℝ}
    (hb : (f 0).2 = padKernel I J a + probeBorder u v)
    (hr : (f 0).1.re ≤ 0)
    (hsk : (hsSection s a)ᴴ = -hsSection s a)
    (hA : ‖block s a J‖ ≤ A) (hd : ∀ k, ‖iteratedDeriv k f 0‖ ≤ D k)

include hb hr hsk hA hd

theorem relative_circle (n : ℕ) {z : ℂ} (hz : ‖z‖ = ((1+A)*markScale D n)⁻¹) :
    ‖restoredCut (borderSet J s) (sourceTaylor f 0 n z)‖ ≤
      exp 1 * (‖regularizedDet (hsSection s a)‖ * overhead ‖probeBorder u v‖) := by
  let T := sourceTaylor f 0 n z
  let H := T - f 0
  let E := hsSection (borderSet J s) H.2
  have hs : 0 ≤ A := (norm_nonneg _).trans hA
  have hh : (1+A)*‖H‖ ≤ 1 := radius_control n hs hd hz
  have he : (1+‖block s a J‖)*‖E‖ ≤ 1 :=
    (mul_le_mul (add_le_add le_rfl hA) ((hs_section_norm _ _).trans (norm_snd_le H))
      (norm_nonneg E) (by positivity)).trans hh
  have hu := relative_price _ _ _ (block_skew s a hsk) (no_trace s a u v)
    (sandwich s a u v) he (hs_section_norm _ (probeBorder u v))
  rw [block_det] at hu
  have ht : hsSection (borderSet J s) T.2 = block s a J + (edge s u v + E) := by
    rw [← add_assoc]
    change hsSection (borderSet J s) T.2 =
      hsSection (borderSet J s) (padKernel I J a + probeBorder u v) + E
    rw [←hb]
    exact (add_sub_cancel _ _).symm
  have hc : T.1.re ≤ 1 := by
    have gh : ‖H‖ ≤ 1 :=
      (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right hs)).trans hh
    have hh' : (T.1 - (f 0).1).re ≤ 1 :=
      (Complex.re_le_norm _).trans ((norm_fst_le H).trans gh)
    rw [Complex.sub_re] at hh'
    linarith only [hr,hh']
  change ‖restoredCut (borderSet J s) T‖ ≤ _
  rw [restoredCut,norm_mul,Complex.norm_exp,ht]
  exact mul_le_mul (Real.exp_le_exp.mpr hc) hu (norm_nonneg _) (exp_pos _).le

theorem relative_coefficient (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ‖response (restoredCut (borderSet J s) ∘ f) n‖ ≤
      exp 1 * (‖regularizedDet (hsSection s a)‖ * overhead ‖probeBorder u v‖) *
        ((1+A)*markScale D n)^n := by
  let Q := sourceTaylor f 0 n
  have hs : 0 ≤ A := (norm_nonneg _).trans hA
  have hm := marks_one n (D:=D) (fun k => (norm_nonneg _).trans (hd k))
  have hp : 0 < (1+A)*markScale D n := mul_pos (by positivity) (zero_lt_one.trans_le hm)
  have hol := ((cut_regular (borderSet J s)).differentiable (by decide)).comp
    (source_taylor_holo f 0 n)
  have c := pole_cauchy_coefficient_bound (inv_pos.mpr hp) hol.differentiableOn
    (fun z hz => relative_circle s a u v hb hr hsk hA hd n (mem_sphere_zero_iff_norm.mp hz)) n
  rw [response,real_cut_jet f hf n]
  simpa only [poleTaylorCoeff,inv_inv] using c

end UV.CriticalWilson.Simultaneous
