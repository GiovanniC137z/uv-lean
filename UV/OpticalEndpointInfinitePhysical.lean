import UV.OpticalEndpointInfiniteGraph
import UV.OpticalEndpointInfiniteFourier

/-! Specialize the visit theorem to the two heat symbols. Scalar and Clifford matrix entries are evaluated after all unit-direction derivatives at the shifted spatial momentum. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace ContinuousLoop

open Product Model

namespace Fiber
variable {X : Type} [MeasurableSpace X] {n : ℕ} (K : Fiber X n)

open UV.FixedShell Clifford
variable {d c : ℕ} {s : K.Base→Spatial} {u : K.Base→Directions d}

theorem scalar_visit (hs : Measurable s) (hu : Measurable u) (hc : c≤d) (hn : c≤2*n) :
    ∃ H : K.Vertex,H.value=K.paidHop K.M.scalarSeed Complex.ofRealCLM s u c :=
  K.hop_rule _ (twoBand_gaussian_hop_smooth _ _) _ hs hu hc hn (K.M.scalar_mark d)

theorem spin_visit (i j : Slot) (hs : Measurable s) (hu : Measurable u) (hc : c≤d) (hn : c≤2*n) :
    ∃ H : K.Vertex,H.value=K.paidHop K.M.spinSeed (spinEntry i j) s u c :=
  K.hop_rule _ (vhop_smooth _ _) _ hs hu hc hn (K.M.spin_mark d)

theorem degree_le (l : List (Fin n)) : K.degree l≤l.length := by
  unfold degree
  induction l with
  | nil => simp
  | cons i l h =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,orders] at h ⊢
    split <;> omega

theorem degree_fit {l r : List (Fin n)} (a : l.Nodup) (b : r.Nodup) :
    K.degree l+K.degree r≤2*n := by
  have u:=K.degree_le l
  have v:=K.degree_le r
  have s:=List.Nodup.length_le_card a
  have t:=List.Nodup.length_le_card b
  simp only [Fintype.card_fin] at s t
  omega

theorem carrier_shift {ι : Type} [Fintype ι] (q : K.Base→ι→Spatial) (v : K.Base→ι→ℝ)
    (hq : ∀ i,Measurable (fun x=>q x i)) (hv : ∀ i,Measurable (fun x=>v x i))
    (hs : Measurable s) :
    Measurable (fun x=>s x+∑ i,v x i • q x i) :=
  hs.add (Finset.measurable_sum _ (fun i _=>(hv i).smul (hq i)))

end Fiber

end ContinuousLoop

end UV.OpticalMoment
