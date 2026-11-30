import UV.WilsonWienerModes
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Real periodic lifts of matrix symbols on the physical length torus.
A coordinate derivative is independent of the choice of representatives. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set Filter MeasureTheory Finset AddCircle UnitAddTorus
open scoped Topology Matrix.Norms.L2Operator
attribute [local instance] Real.fact_zero_lt_one
abbrev Chart := Fin 4→ℝ
def chartPoint (a : Chart) : LengthTorus := fun j => (a j:UnitAddCircle)
def chartRep (x : LengthTorus) : Chart := fun j => (AddCircle.equivIoc (1:ℝ) 0 (x j):ℝ)
def axis (j : Fin 4) : Chart := Pi.single j 1

theorem chart_rep (x : LengthTorus) : chartPoint (chartRep x)=x := by
  funext j
  exact (AddCircle.equivIoc (1:ℝ) 0).symm_apply_apply (x j)

theorem chart_rep_cube (x : LengthTorus) : chartRep x∈Icc (0:Chart) 1 := by
  constructor
  · exact fun j => ((AddCircle.equivIoc (1:ℝ) 0 (x j)).2.1).le
  · exact fun j => (AddCircle.equivIoc (1:ℝ) 0 (x j)).2.2.trans_eq (zero_add 1)

theorem chart_rep_measurable : Measurable chartRep := by
  apply measurable_pi_lambda
  intro j
  exact measurable_subtype_coe.comp ((AddCircle.measurableEquivIoc (1:ℝ) 0).measurable.comp (measurable_pi_apply j))

theorem chart_add (a b : Chart) : chartPoint (a+b)=chartPoint a+chartPoint b := rfl

structure SmoothLength (F : Symbol) where
  lift : Chart→DiracMatrix
  smooth : ContDiff ℝ (⊤:ℕ∞) lift
  read : ∀ a,F (chartPoint a)=lift a

variable {F : Symbol}
theorem SmoothLength.stronglyMeasurable (H : SmoothLength F) : StronglyMeasurable F := by
  have eq : F=H.lift ∘ chartRep := funext fun x => (congrArg F (chart_rep x)).symm.trans (H.read (chartRep x))
  rw [eq]; exact H.smooth.continuous.stronglyMeasurable.comp_measurable chart_rep_measurable

theorem SmoothLength.bounded (H : SmoothLength F) : ∃ C : ℝ,∀ x,‖F x‖≤C := by
  obtain ⟨C,h⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (0:Chart) 1) H.smooth.continuous.continuousOn
  exact ⟨C,fun x => (chart_rep x ▸ H.read (chartRep x)) ▸ h _ (chart_rep_cube x)⟩

private theorem fderiv_lifts (H : SmoothLength F) {u v : Chart} (eq : chartPoint u=chartPoint v) :
    fderiv ℝ H.lift u=fderiv ℝ H.lift v := by
  have E : (fun t => H.lift (u+t))=(fun t => H.lift (v+t)) := by
    funext t; rw [←H.read,←H.read,chart_add,chart_add,eq]
  have shift (a : Chart) : fderiv ℝ (fun t => H.lift (a+t)) 0=fderiv ℝ H.lift a := by
    have da := H.smooth.differentiable (by norm_num) (a+0)
    simpa using (da.hasFDerivAt.comp 0 ((hasFDerivAt_id 0).const_add a)).fderiv
  exact (shift u).symm.trans ((congrArg (fun f : Chart→DiracMatrix => fderiv ℝ f 0) E).trans (shift v))

def coordDerivative (H : SmoothLength F) (j : Fin 4) : Symbol :=
  fun x => fderiv ℝ H.lift (chartRep x) (axis j)

def SmoothLength.coord (H : SmoothLength F) (j : Fin 4) : SmoothLength (coordDerivative H j) where
  lift a := fderiv ℝ H.lift a (axis j)
  smooth := (H.smooth.fderiv_right (m:=(⊤:ℕ∞)) (by simp)).clm_apply contDiff_const
  read a := congrArg (fun d : Chart→L[ℝ]DiracMatrix => d (axis j)) (fderiv_lifts H (chart_rep _))

theorem SmoothLength.line_derivative (H : SmoothLength F) (j : Fin 4) (x : LengthTorus) (t : ℝ) :
    HasDerivAt (fun r => F (x+chartPoint (r • axis j))) (coordDerivative H j (x+chartPoint (t • axis j))) t := by
  let a := chartRep x
  have coord (r : ℝ) : chartPoint (a+r • axis j)=x+chartPoint (r • axis j) := by rw [chart_add,chart_rep]
  have eq : (fun r => F (x+chartPoint (r • axis j)))=(fun r => H.lift (a+r • axis j)) :=
    funext fun r => coord r ▸ H.read _
  rw [eq,←coord,(H.coord j).read]
  have d := H.smooth.differentiable (by norm_num) (a+t • axis j)
  simpa using d.hasFDerivAt.comp_hasDerivAt t (((hasDerivAt_id t).smul_const (axis j)).const_add a)

end UV.WilsonWiener
