import UV.PhotonLimitIntegrate
import UV.PhotonLimitSensorSide

/-! The reflection and translation subspaces are preserved under real Schwartz testing in the appropriate time region. -/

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


set_option synthInstance.maxHeartbeats 160000

theorem pair_beam (f:Profile) (v:Spatial) (σ τ:View) (n:ℕ)
    (V:Submodule ℝ (Input×Input)) (h:IsClosed (V:Set (Input×Input)))
    (a:∀ x,f x≠0→((G.S n).sample (point v (σ x)),(G.S n).sample (point v (τ x)))∈V):
    ((G.beam f v σ).1 n,(G.beam f v τ).1 n)∈V:=by
  let R:=read G.law n
  let u (η:View) (x:Event):=R (G.ray f v η x)
  have c (η:View):Continuous (u η):=R.continuous.comp (G.ray_ct f v η)
  have d (η:View):Integrable (u η):=R.integrable_comp (G.ray_int f v η)
  let g:Event→Input×Input:=fun x=>(u σ x,u τ x)
  have i:Integrable g:=(d σ).prodMk (d τ)
  have b:∀ x,g x∈V:=by
    intro x
    change (f x • (G.S n).sample (point v (σ x)),f x • (G.S n).sample (point v (τ x)))∈V
    by_cases e:f x=0
    · rw [e,zero_smul,zero_smul];exact V.zero_mem
    exact V.smul_mem _ (a x e)
  have k:=closed_read V h ((c σ).prodMk (c τ)) i b
  rw [beam_at,beam_at]
  suffices r:(∫ x,g x)=(∫ x,u σ x,∫ x,u τ x) by rw [r] at k;exact k
  exact Prod.ext ((ContinuousLinearMap.fst ℝ Input Input).integral_comp_comm i).symm
    ((ContinuousLinearMap.snd ℝ Input Input).integral_comp_comm i).symm

theorem translate_beam (f:Profile) (v:Spatial) (n:ℕ) (h:Event):
    ((G.beam f v plain).1 n,(G.beam f v (move h)).1 n)∈(G.S n).moved h:=
  G.pair_beam f v _ _ n _ ((G.S n).shifted h).isClosed_topologicalClosure
    (fun x _=>(G.S n).move_sensor h x.1 x.2 v)

def forward (f:Profile):Prop:=∀ x:Event,x.1<0→f x=0
theorem reflect_beam (f:Profile) (v:Spatial) (n:ℕ) (p:forward f):
    ((G.beam f v turn).1 n,(G.beam f v plain).1 n)∈(G.S n).reflected:=
  G.pair_beam f v _ _ n _ (G.S n).mirror.isClosed_topologicalClosure
    (fun x b=>(G.S n).reflect_sensor x.1 (le_of_not_gt fun c=>b (p x c)) x.2 v)

end Family
end Cell
end UV.PhotonLimit
