import UV.PhotonLimitFreeBulk
import UV.PhotonLimitFreeFixed

/-! The countable dense probes approximate every space-time and polarization argument uniformly over the entire chosen sequence of boxes. -/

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


open Mesh
variable (S:ℕ→Cell) (r:Tendsto (fun n=>(S n).R) atTop atTop)
include r

theorem dense_probes {a:ℕ→Probe} (d:DenseRange a) (z:Probe) (ε:ℝ) (p:0<ε):
    ∃ i,∀ n,dist ((S n).sample z) ((S n).sample (a i))≤ε:=by
  let l:=𝓝 z ×ˢ (atTop:Filter ℕ)
  have m:Tendsto (fun x:Probe×ℕ=>dist ((S x.2).sample z) ((S x.2).sample x.1)) l (𝓝 0):=
    moving_norm (J:=Probe×ℕ) (S:=fun x=>S x.2) (l:=l) (u:=fun _=>z) (v:=Prod.fst) (z:=z) (r.comp tendsto_snd) tendsto_const_nhds tendsto_fst
  obtain ⟨P,b,Q,c,u⟩:=eventually_prod_iff.mp (m.eventually (gt_mem_nhds p))
  obtain ⟨N,f⟩:=eventually_atTop.mp c
  have t:∀ᶠ x in 𝓝 z,∀ i∈Iio N,dist ((S i).sample z) ((S i).sample x)<ε:=by
    apply (eventually_all_finite (finite_Iio _)).mpr
    intro i _
    have v:=((S i).sample_cont.tendsto z).dist (tendsto_const_nhds (x:=(S i).sample z))
    rw [dist_self] at v
    exact (v.eventually (gt_mem_nhds p)).mono fun _ h=>by rw [dist_comm];exact h
  obtain ⟨i,g,w⟩:=d.mem_nhds (b.and t)
  refine ⟨i,fun n=>?_⟩
  rcases lt_or_ge n N with h|h
  · exact (w _ h).le
  exact (u g (f _ h)).le


end Cell
end UV.PhotonLimit
