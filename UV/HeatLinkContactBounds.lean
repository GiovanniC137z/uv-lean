import UV.HeatLinkContactEnvelope

/-! Mixed estimates for arbitrary transverse contacts on the actual hopping operator. The matrix norm is the full Hilbert–Schmidt norm. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Contact

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop Periodic
open UV.HeatBulk.Variation UV.WilsonCharge
open scoped ComplexInnerProductSpace
variable {b : Frame} {σ : ℝ} (hs : 0<σ) (e : ℝ)
variable (S : List (Connection b)) (F B : Connection b)
open UV.CriticalWilson UV.CellSpectrum

theorem full_mixed :
    mixed (fun F : Connection b => fullHop b hs e F.ha) S = op hs e S.reverse := by
  rw [←show op hs e [] = (fun F : Connection b => fullHop b hs e F.ha) from
    funext (actual hs e),op_mixed,List.append_nil]

theorem matrix_identity {I : Type} [Countable I] (d : HilbertBasis I ℂ (SpinSpace b)) :
    ‖mixed (matrix hs e d []) S F‖^2 =
      ∑' j, ‖mixed (fun F : Connection b => fullHop b hs e F.ha) S F (d j)‖^2 := by
  rw [matrix_mixed,List.append_nil,full_mixed]
  exact table_sq _ _ _

theorem reverse_amount : amount σ e S.reverse = amount σ e S := by
  simp [amount,scale,List.map_reverse,List.prod_reverse]

theorem contacts (D : ChordFrame) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ : ℝ} (hs : 0<σ), σ≤1 → ∀ e
      (S : List (Connection D.basis)) (F : Connection D.basis),
      ‖mixed (fun F : Connection D.basis => fullHop D.basis hs e F.ha) S F‖ ≤
        4*price (S.length+1)*scale e S*σ^S.length/σ ∧
      ‖mixed (matrix hs e (blockBasis D) []) S F‖ ≤
        C*price (S.length+1)*scale e S*σ^S.length/σ^3 := by
  obtain ⟨C,n,h⟩ := matrix_size D
  refine ⟨C,n,?_⟩
  intro σ hs h1 e S F
  rw [full_mixed,matrix_mixed,List.append_nil]
  constructor
  · apply (operator_size hs e S.reverse F).trans_eq
    rw [reverse_amount,amount]
    ring
  · apply (h hs h1 e S.reverse F).trans_eq
    rw [reverse_amount,amount]
    ring


end UV.SlabPhoton.Contact
