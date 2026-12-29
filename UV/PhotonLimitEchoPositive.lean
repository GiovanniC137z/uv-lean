import UV.PhotonLimitEchoMatrix

/-! Both covariance comparisons and the entire time-reflected cone on each spatial pair, with the volume-independent constants of the slab. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
namespace TimeLimit
variable {S:Cell} (D:S.TimeLimit)

variable {I:Type} [Fintype I] {δ:ℝ} (h:Maxwell D.P δ D.A) (e:δ<1)

theorem reflected_mode (k:Mode) (v:Spatial) (t w:I→ℝ) (p:∀ i,0≤t i):
    0≤Spectral.quad (S.echo D.A k v v) t w 0:=by
  have b:S.Paired (S.packet k v (fun i=> -t i) w) (S.packet k v t w):=
    Paired.sum _ _ _ (fun i=>(S.pair_half k _ v (p i)).smul _)
  have q:=mul_nonneg (freq_pos S.pos k).le (D.reflected b)
  rw [cov,D.stationary.gram] at q
  apply q.trans_eq
  simp only [Spectral.quad,add_zero]
  refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
  rw [←D.stationary.symmetry k v (-t i-t j),neg_sub,sub_neg_eq_add,add_comm]

include h e
theorem mode_comparison (k:Mode) (v:Spatial) (t w:I→ℝ):
    (1+δ)⁻¹*Spectral.toe (core (p S.R k) v v) t w ≤
      Spectral.toe (S.echo D.A k v v) t w ∧
    Spectral.toe (S.echo D.A k v v) t w ≤
      (1-δ)⁻¹*Spectral.toe (core (p S.R k) v v) t w:=by
  have a:core (p S.R k) v v=S.echo trivialMap k v v:=funext fun _=>(S.free_echo ..).symm
  rw [a,(free_stationary S).cost,D.stationary.cost,mul_left_comm,mul_left_comm (1-δ)⁻¹]
  have g:=(h (S.packet k v t w)).2
  simp only [trivialMap,ContinuousLinearMap.id_apply,inv_mul_eq_div]
  exact ⟨mul_le_mul_of_nonneg_left g.1 (freq_pos S.pos _).le,
    mul_le_mul_of_nonneg_left (g.2 e) (freq_pos S.pos _).le⟩

end TimeLimit
end Cell
end UV.PhotonLimit
