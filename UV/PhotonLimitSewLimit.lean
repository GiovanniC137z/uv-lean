import UV.PhotonLimitSewGram
import UV.PhotonLimitReplicaLimit

/-! Unequal-slab reflection positivity for the unprojected neutral vacuum. The shared boundary law and the two independent innovations are integrated before taking the limit. -/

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

open Sew
variable {I:Type} [Fintype I] (u:I→ℝ) (b:∀ i,0≤u i) (F:I→Face S)

include b
theorem cut_good (V:I→I→Deck) (e:∀ i j n z x y,emit n (V i j) (z,x,y)=
    (F i).hear n z x-(F j).hear n z y) (n:ℕ):
    Good (fun i j=>∫ x,S.cooked (splitTime (u i) (u j))
      (width (u i) (u j)) (V i j) n x ∂noise):=by
  let μ:=white Key
  let K:=S.kernel u V n
  have a (i j:I):Integrable (S.cooked (splitTime (u i) (u j)) (width (u i) (u j))
      (V i j) n) noise:=
    (integrable_const _).mono' (S.cook_m _ _ _ _).aestronglyMeasurable
      (ae_of_all _ (S.cook_b _ _ _ _))
  simp_rw [fun i j=>integral_prod _ (a i j)]
  apply good_int μ (fun z i j=>Replicas.main μ (K z i j)) (fun i j=>(a i j).integral_prod_left)
  intro z
  apply replicas_good μ (K z)
  · exact fun i j=>(S.cook_m (splitTime (u i) (u j)) (width (u i) (u j)) (V i j) n).comp
      (measurable_const.prodMk measurable_id)
  · exact fun i j=>⟨_,fun _=>S.cook_b _ _ (V i j) n _⟩
  intro r x
  exact S.at_cut (fun i:I × Fin r=>u i.1) (fun i=>b i.1)
    (fun i=>F i.1) (fun i j=>V i.1 j.1) (fun i j=>e i.1 j.1) n z (fun i=>x i.2)

theorem reflection:Good (fun i j=>S.paired (u i) (u j) (F i) (F j)):=by
  choose V a h using fun i j=>(F i).split (F j) (splitTime (u i) (u j))
  exact Good.limit (S.cut_good u b F V h)
    (fun i j=>S.cook_limit _ _ _ _ (a i j))

end Cell
end UV.PhotonLimit
