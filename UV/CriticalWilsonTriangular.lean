import UV.CriticalWilsonThird
import UV.ZeroNormalize

/-! Triangular division at finite order. This algebra does not require the denominator or numerator to have ordinary derivatives beyond the order known independently. -/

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

theorem convolution (a:B 0≠0) (k:ℕ):
    A k=∑ i∈Finset.range (k+1),divideSeries A B i * B (k-i):=by
  rw [Finset.sum_range_succ,Nat.sub_self,←Fin.sum_univ_eq_sum_range
    (fun i=>divideSeries A B i * B (k-i))]
  conv_rhs=>rhs;lhs;rw [divideSeries]
  rw [div_mul_cancel₀ _ a,add_sub_cancel]

theorem triangle (F:ℕ→ℕ→ℂ) (n:ℕ):
    (∑ k∈Finset.range (n+1), ∑ i∈Finset.range (k+1),F i (k-i))=
      ∑ i∈Finset.range (n+1),∑ j∈Finset.range (n-i+1),F i j:=by
  have a (k:ℕ) (l:k∈Finset.range (n+1)):
      ∑ i∈Finset.range (k+1),F i (k-i)=∑ i∈Finset.range (n+1),if i≤k then F i (k-i) else 0:=by
    rw [←Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_range] at *
    omega
  rw [Finset.sum_congr rfl a,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i l
  rw [←Finset.sum_filter]
  have t: (Finset.range (n+1)).filter (fun k=>i≤k)=Finset.Ico i (n+1):=by
    ext k
    simp [and_comm]
  rw [t,Finset.sum_Ico_eq_sum_range]
  rw [show n+1-i=n-i+1 by have:=Finset.mem_range.mp l;omega]
  simp

theorem polynomial_division (A:ℕ→ℂ) (a:B 0≠0) (n:ℕ) (x:ℝ):
    poly A n x=∑ i∈Finset.range (n+1),(x^i • divideSeries A B i)*poly B (n-i) x:=by
  let F (i j:ℕ):=(x^i • divideSeries A B i)*(x^j • B j)
  apply Eq.trans _ ((triangle F n).trans (by simp only [F,poly,Finset.mul_sum]))
  unfold poly
  apply Finset.sum_congr rfl
  intro k _
  rw [convolution (A:=A) a k,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i h
  have p:x^k=x^i*x^(k-i):=(congrArg (x^·) (Nat.add_sub_of_le
    (Nat.le_of_lt_succ (Finset.mem_range.mp h))).symm).trans (pow_add ..)
  rw [p]
  simp only [F,Complex.real_smul,Complex.ofReal_mul]
  ring


end UV.CriticalWilson
