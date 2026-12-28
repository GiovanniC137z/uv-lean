import UV.ParityAnalyticLocalLog
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The analytic sheet on the upper half-plane uses exactly the
fourth-quadrant root of the parity-even spectral variable. The sign
of the pole prescription on the charged sector plane is untouched. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

def sheet (z : ℂ) := root (-z.re) z.im

theorem sheet_cont : Continuous sheet := by
  have he (z : ℂ) : sheet z =
      (rootReal (-z.re) z.im:ℂ) - (rootReal z.re z.im:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [sheet,root]
  rw [show sheet=_ from funext he]
  unfold rootReal
  fun_prop

theorem sheet_below {z : ℂ} (h : 0<z.im) : (sheet z).im<0 :=
  (root_quadrant _ h).2

theorem sheet_square {z : ℂ} (h : 0<z.im) : -(sheet z ^ 2)=z := by
  rw [sheet,root_square _ h]
  simp

theorem above {z : ℂ} (h : 0<z.im) : ∀ᶠ w in 𝓝 z,0<w.im :=
  Complex.continuous_im.continuousAt.eventually (lt_mem_nhds h)

theorem below {z : ℂ} (h : z.im<0) : ∀ᶠ w in 𝓝 z,w.im<0 :=
  Complex.continuous_im.continuousAt.eventually (gt_mem_nhds h)

theorem sheet_diff {z : ℂ} (hz : 0<z.im) : DifferentiableAt ℂ sheet z := by
  have hne {w : ℂ} (hw : 0<w.im) : sheet w+sheet z≠0 := by
    intro h
    have hh := congrArg Complex.im h
    rw [Complex.add_im,Complex.zero_im] at hh
    linarith [sheet_below hz,sheet_below hw]
  have h : HasDerivAt sheet (-(sheet z+sheet z)⁻¹) z := by
    rw [hasDerivAt_iff_tendsto_slope]
    have ht : Tendsto (fun w => -(sheet w+sheet z)⁻¹) (𝓝[≠] z) (𝓝 (-(sheet z+sheet z)⁻¹)) :=
      (((sheet_cont.continuousAt.add continuousAt_const).inv₀ (hne hz)).neg).continuousWithinAt
    refine ht.congr' ?_
    filter_upwards [(above hz).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw h
    have h0 : w-z≠0 := sub_ne_zero.mpr h
    have hs : sheet w+sheet z≠0 := hne hw
    rw [slope_def_field]
    field_simp
    linear_combination (sheet_square hw) - (sheet_square hz)
  exact h.differentiableAt

def Holomorphic {n : ℕ} (G : Covariance n) : Prop :=
  ∀ z : ℂ,0<z.im → ∀ i j,DifferentiableAt ℂ (fun t => G.G t i j) z

variable {n : ℕ} (G : Covariance n)

theorem lower_branch {z : ℂ} (h : z.im<0) : G.G z=(G.G (conj z))ᴴ := by
  simpa using G.reflect (conj z) (by simpa using h)

theorem upper_cont {z : ℂ} (h : 0<z.im) : ContinuousAt G.G z :=
  (G.upper.continuousAt (above h))

theorem lower_cont {z : ℂ} (h : z.im<0) : ContinuousAt G.G z := by
  have he : G.G =ᶠ[𝓝 z] fun t => (G.G (conj t))ᴴ := (below h).mono fun _ ht => lower_branch G ht
  exact (((continuous_id (X:=Mat n)).matrix_conjTranspose.continuousAt.comp
    ((upper_cont G (z:=conj z) (by simpa using h)).comp
      Complex.continuous_conj.continuousAt))).congr_of_eventuallyEq he.symm

theorem upper_log (ha : Holomorphic G) {z : ℂ} (h : 0<z.im) :
    DifferentiableAt ℂ (fun w => traceLog (G.G w)) z :=
  trace_diff (upper_cont G h) (ha z h)
    ((above h).mono fun w hw => clear_sign (.inl (G.sign w hw)))

theorem lower_log (ha : Holomorphic G) {z : ℂ} (h : z.im<0) :
    DifferentiableAt ℂ (fun w => traceLog (G.G w)) z := by
  have hu := (upper_log G ha (z:=conj z) (by simpa using h)).conj_conj
  rw [starRingEnd_self_apply] at hu
  apply hu.congr_of_eventuallyEq
  filter_upwards [below h] with w hw
  rw [lower_branch G hw,trace_reflect _ (G.sign (conj w) (by simpa using hw))]
  rfl

def paritySymbol (z : ℂ) := G.psi (-z.re) z.im

theorem symbol_diff (ha : Holomorphic G) {z : ℂ} (hz : 0<z.im) :
    DifferentiableAt ℂ (paritySymbol G) z := by
  have h := sheet_diff hz
  have hh : 0<(-sheet z).im := by simpa using sheet_below hz
  exact (((lower_log G ha (sheet_below hz)).comp z h).add
    ((upper_log G ha hh).comp z h.neg)).div_const 2

theorem parity_bound {z : ℂ} (h : 0<z.im) :
    |(-2)*(paritySymbol G z).im/Real.pi|≤n := G.interior_bound _ h

end UV.ParityFinish
