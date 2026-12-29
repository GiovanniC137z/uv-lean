import UV.RelativisticFlightTowerGrid

/-! Translated summability at every exponent strictly larger than dimension, uniform in the twist or mark displacement. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open Product
namespace Model
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
open UV.EuclideanLattice
variable {N:ℕ}
namespace Grid
variable {d:Fin N→ℝ} (hd:∀ i,0<d i) (y:UV.EuclideanLattice.Point N)

def shell (r:ℝ) (p:UV.EuclideanLattice.Point N):=(1+‖p‖)^(-r)
theorem shell_nn (r:ℝ) (p:UV.EuclideanLattice.Point N):0≤shell r p:=by unfold shell; positivity

theorem compare {r a:ℝ} (hr:0≤r) {p q:UV.EuclideanLattice.Point N} (h:‖p-q‖≤a):
    shell r q≤(1+a)^r*shell r p:=by
  have k:0≤a:=(norm_nonneg _).trans h
  have m:1+‖p‖≤(1+a)*(1+‖q‖):=by
    have t:=norm_add_le (p-q) q
    rw [sub_add_cancel] at t
    nlinarith [mul_nonneg k (norm_nonneg q)]
  have c:=rpow_le_rpow (by positivity) m hr
  rw [mul_rpow (by positivity) (by positivity)] at c
  unfold shell
  rw [rpow_neg (by positivity),rpow_neg (by positivity),←div_eq_mul_inv,le_div_iff₀ (by positivity),
    inv_mul_eq_div,div_le_iff₀ (by positivity)]
  exact c

def ceiling (d:Fin N→ℝ) (r:ℝ):=
  ((1+∑ i,d i)^r*(∫ p:UV.EuclideanLattice.Point N,shell r p))/(∏ i,d i)

include hd in
theorem clipped {r:ℝ} (hr:(N:ℝ)<r) :
    Summable (fun j:UV.EuclideanLattice.Index N=>shell r (point d y j)) ∧
    (∑' j:UV.EuclideanLattice.Index N,shell r (point d y j))≤ceiling d r:=by
  have g:Integrable (shell (N:=N) r):=integrable_one_add_norm (by simpa)
  have u:0≤r:=(Nat.cast_nonneg N).trans hr.le
  have a:=g.const_mul ((1+∑ i,d i)^r)
  have b (p:UV.EuclideanLattice.Point N):shell r (chosen d y p)≤(1+∑ i,d i)^r*shell r p:=compare u (near hd y p)
  have c:Integrable (fun p=>shell r (chosen d y p)):=a.mono' (by
    have m:Measurable (shell (N:=N) r):=by unfold shell;fun_prop
    exact (m.comp (chosen_m d y)).aestronglyMeasurable) (ae_of_all _ fun p=>by
      rw [Real.norm_of_nonneg (shell_nn ..)]; exact b p)
  have j:=accounted hd y _ c
  have pos:0<∏ i,d i:=Finset.prod_pos fun i _=>hd i
  refine ⟨(summable_mul_left_iff pos.ne').mp j.summable,?_⟩
  rw [ceiling,le_div_iff₀ pos,mul_comm _ (∏ i,d i),←tsum_mul_left,j.tsum_eq,←integral_const_mul]
  exact integral_mono c a b

end Grid
end Tower
end Model
end UV.OpticalMoment
