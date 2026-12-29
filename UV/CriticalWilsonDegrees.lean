import UV.CriticalWilsonClosure

/-! The exponential in an actual probe amplitude may be expanded absolutely. This expansion is in the external amplitude alone. It makes no claim about convergence in electric charge. -/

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

variable {D:ChordFrame} {Z:Sample→ℝ} {J:Sample→ℂ}

theorem Lifted.pow (g:Lifted D J) (n:ℕ):Lifted D (fun X=>J X^n):=by
  induction n with
  | zero=>simp only [pow_zero];exact lifted_const _ _
  | succ n ih=>simp only [pow_succ];exact ih.mul g

theorem Lifted.sum {F:Type} (S:Finset F) {A:F→Sample→ℂ} (g:∀ i,Lifted D (A i)):
    Lifted D (fun X=>∑ i∈S,A i X):=by
  induction S using Finset.induction_on with
  | empty=>simp only [Finset.sum_empty];exact lifted_const _ _
  | insert i t hi h=>simp only [Finset.sum_insert hi];exact (g i).add h

def pol (z:ℂ) (S:Finset ℕ):=∑ n∈S,z^n/(n.factorial:ℂ)

theorem pol_limit (z:ℂ):Tendsto (pol z) atTop (𝓝 (Complex.exp z)):=by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp ℂ z

theorem pol_cap (z:ℂ) (S:Finset ℕ):‖pol z S‖≤exp ‖z‖:=by
  have h:HasSum (fun n:ℕ=>‖z‖^n/(n.factorial:ℝ)) (exp ‖z‖):=by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ _
  apply (norm_sum_le _ _).trans
  simp only [norm_div,norm_pow,Complex.norm_natCast]
  exact h.summable.sum_le_tsum S (fun _ _=>by positivity) |>.trans_eq h.tsum_eq

theorem lifted_pol (h:Lifted D J) (p:ℂ) (S:Finset ℕ):
    Lifted D (fun X=>pol (p*J X) S):=by
  simp only [pol,div_eq_mul_inv]
  exact Lifted.sum S (A:=fun n X=>(p*J X)^n*(n.factorial:ℂ)⁻¹)
    (fun n=>(((lifted_const D p).mul h).pow n).mul (lifted_const D _))


end UV.CriticalWilson
