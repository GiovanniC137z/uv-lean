import UV.RelativisticFlightTowerSum

/-! Every bounded continuous test with the stated algebraic tail has a shift-uniform thermodynamic limit on rectangular tori. -/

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

variable {J:Type} {l:Filter J} [l.IsCountablyGenerated]
  {D:J→Fin N→ℝ} (z:J→UV.EuclideanLattice.Point N)
  (a:∀ j i,0<D j i) (m:∀ i,Tendsto (fun j=>D j i) l (𝓝 0))

include a m in
theorem limit (F:UV.EuclideanLattice.Point N→ℝ) (c:Continuous F)
    {r C:ℝ} (hr:(N:ℝ)<r) (hc:0≤C) (b:∀ p,‖F p‖≤C*shell r p):
    Tendsto (fun j=>(∏ i,D j i)*∑' k,F (point (D j) (z j) k)) l (𝓝 (∫ p,F p)):=by
  have t:Tendsto (fun j=>∑ i,D j i) l (𝓝 0):=by
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ (fun i _=>m i)
  have s (p:UV.EuclideanLattice.Point N):Tendsto (fun j=>chosen (D j) (z j) p) l (𝓝 p):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
      (.of_forall fun _=>norm_nonneg _) (.of_forall fun j=>?_ )
    rw [norm_sub_rev]
    exact near (a j) (z j) p
  have h:Integrable (shell (N:=N) r):=integrable_one_add_norm (by simpa)
  have g:= (h.const_mul ((1+1:ℝ)^r)).const_mul C
  have v (j):Measurable (fun p=>F (chosen (D j) (z j) p)):=
    c.measurable.comp (chosen_m ..)
  have e:=t.eventually (ge_mem_nhds zero_lt_one)
  have cap (j:J) (u:(∑ i,D j i)≤1) (p:UV.EuclideanLattice.Point N):
      ‖F (chosen (D j) (z j) p)‖≤C*((1+1:ℝ)^r*shell r p):=
    (b _).trans (mul_le_mul_of_nonneg_left
      (compare ((Nat.cast_nonneg N).trans hr.le) ((near (a j) (z j) p).trans u)) hc)
  have w:Tendsto (fun j=>∫ p,F (chosen (D j) (z j) p)) l (𝓝 (∫ p,F p)):=
    tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun j=>(v j).aestronglyMeasurable)
      (e.mono fun j u=>ae_of_all _ (cap j u)) g
      (ae_of_all _ fun p=>(c.tendsto p).comp (s p))
  refine w.congr' (e.mono fun j u=>?_ )
  have i:=g.mono' (v j).aestronglyMeasurable (ae_of_all _ (cap j u))
  dsimp only
  rw [←tsum_mul_left,(accounted (a j) (z j) F i).tsum_eq]

end Grid
end Tower
end Model
end UV.OpticalMoment
