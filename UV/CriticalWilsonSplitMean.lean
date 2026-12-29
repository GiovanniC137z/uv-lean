import UV.CriticalWilsonSplitTaylor

/-! Integrated real expansion for families with a shrinking interval of validity. Integrability of negative powers is enough to differentiate a previously integrated derivative. -/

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
open scoped Asymptotics
open private UV.HeatLinkDeterminant.segment UV.HeatLinkDeterminant.cutoff from UV.ChordChargeWindow
local notation "ν" => (volume:Measure DepthPoint)
variable {ρ z C e:ℝ}

def coeff (F:DepthPoint→ℝ→ℂ) (k:ℕ):=
  (k.factorial:ℝ)⁻¹ • (∫ t:DepthPoint,iteratedDeriv k (F t) 0)

theorem split_mean (N:ℕ) (F:DepthPoint→ℝ→ℂ) (p:0<ρ) (b:-1<z)
    (s:∀ t,ContDiff ℝ ∞ (F t)) (i:∀ e:ℝ, Integrable (fun t=>F t e) ν)
    (j:∀ k,Integrable (fun t=>iteratedDeriv k (F t) 0) ν)
    (c:0≤C) (f:∀ t e, ‖F t e‖≤C*t.val^z)
    (a:∀ k,∃ K:ℝ,0≤K ∧ ∀ t x,|x|≤t.val^ρ→‖iteratedDeriv k (F t) x‖≤K*t.val^z):
    Quantified (fun e=>∫ t:DepthPoint,F t e) (coeff F) N ((z+1)/ρ):=by
  choose K k h using a
  let B:=C+∑ n∈Finset.range (N+2),K n
  have l:C≤B:=le_add_of_nonneg_right (Finset.sum_nonneg (fun n _=>k n))
  have g:=c.trans l
  have q:0<z+1:=by linarith only [b]
  refine ⟨B/(z+1),by positivity,fun e he=>?_⟩
  let T:=Finset.range (N+1)
  let P (n:ℕ) (t:DepthPoint):=chargeTerm (F t) e n
  have m (n:ℕ) (_:n∈T):Integrable (P n) ν:=(j n).smul ((n.factorial:ℝ)⁻¹*e^n)
  have v:poly (coeff F) N e=∫ t:DepthPoint,∑ n∈T,P n t:=by
    rw [integral_finset_sum (f:=P) T m,poly]
    apply Finset.sum_congr rfl
    intro n _
    unfold P chargeTerm coeff
    rw [integral_smul,smul_smul,mul_comm]
  rw [v,←integral_sub (i e) (integrable_finset_sum (f:=P) T m),←debt_value b p he]
  apply norm_integral_le_of_norm_le (debt_int b N ρ B e)
  refine .of_forall fun t=>remainder N t (s t) p g he ?_ ?_
  · exact (f t e).trans (mul_le_mul_of_nonneg_right l (rpow_nonneg t.property.1.le _))
  intro n hn x hx
  have u:K n≤B:=(Finset.single_le_sum (f:=K) (fun i _=>k i)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_add_of_nonneg_left c)
  exact (h n t x hx).trans (mul_le_mul_of_nonneg_right u (rpow_nonneg t.property.1.le _))

theorem reindex (k n:ℕ) (F:ℝ→ℂ):
    iteratedDeriv k (iteratedDeriv n F)=iteratedDeriv (k+n) F:=by
  simp only [iteratedDeriv_eq_iterate,Function.iterate_add_apply]

theorem derived_smooth {F:ℝ→ℂ} (f:ContDiff ℝ ∞ F) (n:ℕ):ContDiff ℝ ∞ (iteratedDeriv n F):=by
  apply contDiff_of_differentiable_iteratedDeriv
  intro k _
  rw [reindex]
  exact diff_at_order f _


end UV.CriticalWilson
