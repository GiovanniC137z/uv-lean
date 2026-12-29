import UV.RadialLipschitzApproximation

/-! Pointwise multiplication on the physical Hilbert space. The radial density is already present in the square of the chart representative. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.Decay.Localization

set_option maxHeartbeats 1300000

open Band
open scoped NNReal

structure Bound (w:ℝ→ℝ) (D:ℝ):Prop where
  m:AEStronglyMeasurable w dr
  le:∀ᵐ r ∂dr,|w r|≤D

theorem bounded (W:Weight):Bound W.w W.D:=
  ⟨W.c.continuousOn.aestronglyMeasurable measurableSet_Ioo,
    radial_ae.mono fun r h=>W.value r h⟩

theorem bounded_deriv (W:Weight):Bound (deriv W.w) W.D:=
  ⟨(W.c.deriv_of_isOpen (m:=0) isOpen_Ioo (by simp)).continuousOn.aestronglyMeasurable
    measurableSet_Ioo,radial_ae.mono fun r h=>W.slope r h⟩

variable {S:Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    {w:ℝ→ℝ} {D:ℝ} (a:Bound w D) (u v:Chart.Space S)

def mass (w:ℝ→ℝ) (v:Chart.Space S) :=∫ r,w r^2*‖v r‖^2 ∂dr

theorem norm_sq: ‖u‖^2=∫ r,‖u r‖^2 ∂dr:=by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),L2.inner_def,←integral_re (L2.integrable_inner ..)]
  exact integral_congr_ae (.of_forall fun _=>(norm_sq_eq_re_inner (𝕜:=ℂ) _).symm)

omit [InnerProductSpace ℂ S] in
theorem norm_int:Integrable (fun r=>‖u r‖^2) dr:=by
  have h:MemLp (⇑u) (↑(2:ℕ)) dr:=by simpa using Lp.memLp u
  exact h.integrable_norm_pow (by decide)

theorem Bound.top (a:Bound w D):MemLp w ⊤ dr:=
  MemLp.of_bound a.m D (a.le.mono fun _ h=>by rw [Real.norm_eq_abs];exact h)

def Bound.act (a:Bound w D) (u:Chart.Space S):Chart.Space S:=
  ((Lp.memLp u).smul (r:=2) a.top).toLp _

theorem Bound.rep (a:Bound w D) (u:Chart.Space S) :
    ∀ᵐ r ∂dr,a.act u r=w r • u r:=((Lp.memLp u).smul (r:=2) a.top).coeFn_toLp

theorem Bound.size (a:Bound w D) (u:Chart.Space S) :
    ‖a.act u‖^2=mass w u:=by
  rw [norm_sq,mass]
  refine integral_congr_ae ?_
  filter_upwards [a.rep u] with r h
  rw [h,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

theorem Bound.integrable (a:Bound w D) (u:Chart.Space S):
    Integrable (fun r=>w r^2*‖u r‖^2) dr:=by
  apply (norm_int (a.act u)).congr
  filter_upwards [a.rep u] with r h
  rw [h,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

theorem Bound.control (a:Bound w D) (u v:Chart.Space S):
    ‖a.act u-a.act v‖≤D*‖u-v‖:=by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [a.rep u,a.rep v,Lp.coeFn_sub u v,Lp.coeFn_sub (a.act u) (a.act v),a.le]
    with r e f l m q
  rw [l,m,Pi.sub_apply,Pi.sub_apply,e,f,←smul_sub,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right q (norm_nonneg _)

theorem Bound.continuous (a:Bound w D) :Continuous (a.act (S:=S)):=by
  exact (lipschitzWith_iff_norm_sub_le.mpr
    (show ∀ x y:Chart.Space S,‖a.act x-a.act y‖≤((⟨|D|,abs_nonneg D⟩:ℝ≥0):ℝ)*‖x-y‖
      from fun x y=>(a.control x y).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)))).continuous


end UV.WilsonForm.Decay.Localization
