import UV.CriticalWilsonInsert

/-! All finite moments for Gaussian exponentials and their polynomial prefactors, including correlated directions. These bounds also apply to the norms of the finite-dimensional source derivatives. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
local notation "μ" => commonGaussian 4

structure Moment (U:Sample→ℝ):Prop where
  nn:∀ X,0≤U X
  meas:Measurable U
  all:∀ n:ℕ,Integrable (fun X=>U X^n) μ

namespace Moment
variable {U W:Sample→ℝ}

theorem const {x:ℝ} (h:0≤x):Moment (fun _=>x):=⟨fun _=>h,measurable_const,fun _=>integrable_const _⟩

theorem budget (h:Moment U):Budget (fun n=>∫ X,U X^n ∂μ) U:=⟨h.nn,h.meas,h.all,fun _=>le_rfl⟩

theorem mono (h:Moment U) (u:∀ X,0≤W X) (m:Measurable W) (b:∀ X,W X≤U X):Moment W:=by
  refine ⟨u,m,fun n=>(h.all n).mono' (m.pow_const n).aestronglyMeasurable ?_⟩
  exact .of_forall fun X=>by
    rw [Real.norm_of_nonneg (pow_nonneg (u X) n)]
    exact pow_le_pow_left₀ (u X) (b X) n

theorem max (h:Moment U) (k:Moment W):Moment (fun X=>max (U X) (W X)):=
  let d:=h.budget.max k.budget
  ⟨d.nn,d.meas,d.integ⟩

theorem mul (h:Moment U) (k:Moment W):Moment (fun X=>U X*W X):=by
  refine ⟨fun X=>mul_nonneg (h.nn X) (k.nn X),h.meas.mul k.meas,fun n=>?_⟩
  have d:=h.max k
  refine (d.all (2*n)).mono' ((h.meas.mul k.meas).pow_const n).aestronglyMeasurable ?_
  filter_upwards with X
  rw [Real.norm_of_nonneg (pow_nonneg (mul_nonneg (h.nn X) (k.nn X)) n),pow_mul,sq]
  exact pow_le_pow_left₀ (mul_nonneg (h.nn X) (k.nn X))
    (mul_le_mul (le_max_left ..) (le_max_right ..) (k.nn X) (d.nn X)) _

theorem add (h:Moment U) (k:Moment W):Moment (fun X=>U X+W X):=by
  apply ((const zero_le_two).mul (h.max k)).mono (fun X=>add_nonneg (h.nn X) (k.nn X))
    (h.meas.add k.meas)
  intro X
  rw [two_mul]
  exact add_le_add (le_max_left ..) (le_max_right ..)

theorem fin {I:Type} {f:I→Sample→ℝ} (s:Finset I) (h:∀ i,Moment (f i)):
    Moment (fun X=>∑ i∈s,f i X):=by
  induction s using Finset.induction_on with
  | empty=>simp only [Finset.sum_empty];exact const le_rfl
  | insert i s hi ih=>simp only [Finset.sum_insert hi];exact (h i).add ih

theorem insert (h:Moment U):Insert (fun X=>(U X:ℂ)):=by
  refine ⟨Complex.continuous_ofReal.measurable.comp h.meas,?_⟩
  simp only [Complex.norm_real,Real.norm_of_nonneg (h.nn _)]
  exact h.all _

end Moment

structure Signal (Z:Sample→ℝ):Prop where
  meas:Measurable Z
  exp_moment:∀ r:ℝ,Integrable (fun X=>exp (r*|Z X|)) μ

variable {Z:Sample→ℝ}
theorem Signal.cap (h:Signal Z) (r:ℝ):Moment (fun X=>exp (r*|Z X|)):=by
  refine ⟨fun _=>(exp_pos _).le,(h.meas.abs.const_mul _).exp,fun n=>?_⟩
  simp only [←Real.exp_nat_mul,←mul_assoc]
  exact h.exp_moment _

theorem Signal.abs (h:Signal Z):Moment (fun X=>|Z X|):=by
  apply (h.cap 1).mono (fun _=>abs_nonneg _) h.meas.abs
  intro X
  rw [one_mul]
  linarith only [Real.add_one_le_exp |Z X|]


end UV.CriticalWilson
