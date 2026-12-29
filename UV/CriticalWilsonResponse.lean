import UV.CriticalWilsonProductRule

/-! The first three normalized Taylor coefficients at the origin use ordinary factorials whenever the corresponding ordinary derivatives exist. -/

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
open Asymptotics
variable {A B:ℕ→ℂ} {f g:ℝ→ℂ}

variable {q:ℝ→ℂ}
theorem small_response (sq:ContDiff ℝ 2 q) (sg:ContDiff ℝ 2 g) (m:∀ x,f x=q x*g x)
    {n:ℕ} (n₀:n≤3) (t:n=3→ThirdAt q ∧ ThirdAt g):
    response f n=∑ i∈Finset.range (n+1),response q i*response g (n-i):=by
  interval_cases n
  · simp [response,m]
  · simp [response,Finset.sum_range_succ,one_deriv sq sg m,add_comm]
  · simp only [response,Finset.sum_range_succ,Finset.sum_range_zero,iteratedDeriv_succ,
      iteratedDeriv_zero,two_deriv sq sg m]
    norm_num [Nat.factorial,iteratedDeriv_succ,one_deriv sq sg m]
    ring
  · obtain ⟨u,v⟩:=t rfl
    norm_num [response,Finset.sum_range_succ,Nat.factorial,iteratedDeriv_succ,three_deriv sq sg m u v]
    ring

theorem divide_match {n:ℕ} (d:B 0≠0) {Q:ℕ→ℂ}
    (a:∀ k≤n,A k=∑ i∈Finset.range (k+1),Q i*B (k-i)):
    Q n=divideSeries A B n:=by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [divideSeries,a n le_rfl,Finset.sum_range_succ,Nat.sub_self,
      ←Fin.sum_univ_eq_sum_range (fun i=>Q i*B (n-i))]
    have b: (∑ i:Fin n,divideSeries A B i.val*B (n-i.val))=∑ i:Fin n,Q i.val*B (n-i.val):=by
      apply Finset.sum_congr rfl
      intro i _
      rw [ih i.val i.isLt (fun k l=>a k (l.trans i.isLt.le))]
    rw [b,add_sub_cancel_left,mul_div_cancel_right₀ _ d]

theorem response_match {F:ℝ→ℂ} (n:ℕ) (X:ℂ) (h:iteratedDeriv n F 0=X):
    response F n=(n.factorial:ℝ)⁻¹ • X:=by
  rw [response,h,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_mul_inv,mul_comm]


end UV.CriticalWilson
