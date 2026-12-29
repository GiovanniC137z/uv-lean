import UV.ZeroWickWords

/-! Labelled Wick contraction is natural under any map of labels, including repeated and coincident modes. Thus no finite-dimensional cutoff is needed for the alphabet. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.HeatLinkMaxwell UV.MarkedRoot.OrderedAction UV.CurvatureWick

variable {H K:Type} (p:H→K)
theorem wick_labels (n:ℕ) (l:List H):
    matchings n (l.map p)=(matchings n l).map (List.map (Prod.map p p)):=by
  induction n generalizing l with
  | zero => cases l <;> simp [matchings]
  | succ n ih =>
    cases l with
    | nil=>simp [matchings]
    | cons a l=>
      simp only [List.map_cons,matchings,List.zipIdx_map,List.flatMap_map,List.map_flatMap]
      congr 1
      funext y
      rcases y with ⟨b,j⟩
      simp [List.eraseIdx_map,ih,Function.comp_def]

theorem pairing_labels (f:K→K→ℂ) (l:List H):
    pairingSum f (l.map p)=pairingSum (fun i j=>f (p i) (p j)) l:=by
  simp [pairingSum,wick_labels,Function.comp_def]

theorem wick_infinite (F:K→Sample→ℂ) (f:K→K→ℂ)
    (h:∀ (n:ℕ) (u:Fin n→K), WickLaw (F ∘ u) (fun i j=>f (u i) (u j))):
    WickLaw F f:=by
  intro l
  have m:=h _ l.get (List.finRange l.length)
  have e: (List.finRange l.length).map l.get=l:=by simp
  rw [←pairing_labels l.get f,e] at m
  simpa only [show ∀ x,(fun i=>(F ∘ l.get) i x)=(fun j=>F j x) ∘ l.get from fun _=>rfl,
    ←List.map_map,e] using m


end UV.CriticalWilson
