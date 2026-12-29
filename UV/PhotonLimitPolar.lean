import UV.PhotonLimitSandwich
import UV.PhotonLimitAxes

/-! Testing a scalar profile in an arbitrary real direction is exactly the vector-valued test in that polarization. Unit-axis normalization is fixed before passing either limit. -/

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
open Parameters Mesh
namespace Family
variable {P:Parameters} {C q:ℝ} (G:Family P C q)

set_option synthInstance.maxHeartbeats 120000


def polar (v:Spatial) (f:Profile):Tests:=fun i=>v i • f

theorem sample_axis (S:Cell) (v:Spatial) (x:Event):
    S.sample (point v x)=∑ i,v i • S.sample (point (axis i).val x):=by
  have h:=hasSum_sum (s:=Finset.univ) (f:=fun i k=>v i • S.signal x.2 (axis i).val x.1 k)
    (a:=fun i=>v i • S.sample (point (axis i).val x))
    (fun i _=>(S.signal_sum x.2 (axis i).val x.1).hasSum.const_smul (v i))
  rw [←h.tsum_eq]
  refine tsum_congr fun k=>?_
  change S.signal x.2 v x.1 k=_
  conv_lhs =>
    rw [signal,spot,expand_axis v]
  simp only [signal,spot,map_sum,map_smul,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _=>smul_comm _ _ _

theorem axis_integrable (n:ℕ) (f:Profile) (v:Spatial) (τ:View):
    Integrable (fun x=>f x • (G.S n).sample (point v (τ x))):=
  (read G.law n).integrable_comp (G.ray_int f v τ)

theorem wire_axis (f:Profile) (v:Spatial) (τ:View) (n:ℕ):
    G.wire (polar v f) τ n=(G.beam (restore f) v τ).1 n:=by
  rw [wire_sum]
  simp only [channel,beam_at]
  rw [←integral_finset_sum _ (fun i _=>G.axis_integrable n (restore (polar v f i)) (axis i).val τ)]
  apply integral_congr_ae
  filter_upwards with x
  rw [sample_axis (G.S n) v,Finset.smul_sum]
  simp only [polar,map_smul,SchwartzMap.smul_apply,smul_eq_mul,mul_smul]
  exact Finset.sum_congr rfl fun _ _=>smul_comm _ _ _

theorem polar_potential (f:Profile) (v:Spatial) (τ:View):
    G.potential (polar v f) τ=(G.beam (restore f) v τ).2:=by
  have t:=G.wire_match (polar v f) τ
  simp only [wire_axis] at t
  exact t.unique (G.measured (G.beam_mem _ _ _))

end Family
end Cell
end UV.PhotonLimit
