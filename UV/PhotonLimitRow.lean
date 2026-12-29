import UV.PhotonLimitIsometry
import UV.PhotonLimitBand
import UV.PhotonLimitReflectPair

/-! A unit-axis decomposition of vector probes in the real signed-mode oscillator space. -/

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
variable (S:Cell)

def row (k:Mode) (b:Bool) (t:ℝ):Spatial→ₗ[ℝ] Input where
  toFun v:=∑ i,v i • S.tap k (b,i) t
  map_add' v w:=by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c v:=by simp [Finset.smul_sum,mul_smul]

theorem row_apply (k:Mode) (b:Bool) (t:ℝ) (v:Spatial):
    S.row k b t v=∑ i,v i • S.tap k (b,i) t:=rfl

theorem row_cont (k:Mode) (b:Bool) (v:Spatial):Continuous (fun t=>S.row k b t v):=by
  simp only [row_apply]
  exact continuous_finset_sum _ fun i _=>continuous_const.smul (S.tap_cont _ _)

theorem row_local (k:Mode) (b:Bool) (v:Spatial) (s:ℝ):
    S.Local (fun t=>S.row k b (t+s) v):=by
  simp only [row_apply]
  exact local_sum _ (fun i t=>v i • S.tap k (b,i) (t+s)) fun i=>(S.tap_local _ _ _).smul _

theorem row_pair (k:Mode) (b:Bool) (v:Spatial) {t:ℝ} (h:0≤t):
    S.Paired (S.row k b (-t) v) (S.row k b t v):=by
  simp only [row_apply]
  exact Paired.sum _ _ _ fun i=>(Paired.read S _ _ _ h).smul _

theorem rows (k l:Mode) (b d:Bool) (t s:ℝ) (v w:Spatial):
    ⟪S.row k b t v,S.row l d s w⟫=
      if k=l ∧ b=d then ⟪v,w⟫*Spectral.base (freq S.R k) (t-s) else 0:=by
  simp only [row_apply,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,taps,
    Prod.mk.injEq,←and_assoc]
  split
  · rename_i e
    simp [e,mul_ite,PiLp.inner_apply,Finset.sum_mul,Spectral.base,RCLike.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rename_i e
  simp [e]


end Cell
end UV.PhotonLimit
