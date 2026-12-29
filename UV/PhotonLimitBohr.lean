import UV.PhotonLimitPhaseSpace

/-! Stone–Weierstrass for the coordinate characters. Multiplication adds tests and conjugation negates the test. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Testing
variable {F:Type} [AddCommGroup F]


open Algebra Submodule
def coordAlgebra (F:Type) [AddCommGroup F]:StarSubalgebra ℂ C(Space F,ℂ) where
  toSubalgebra:=Algebra.adjoin ℂ (range coordinate)
  star_mem':=by
    change Algebra.adjoin ℂ (range coordinate)≤star (Algebra.adjoin ℂ (range coordinate))
    apply adjoin_le
    rintro _ ⟨f,rfl⟩
    exact subset_adjoin ⟨-f,coordinate_neg f⟩

theorem dense_coord:
    (span ℂ (range (coordinate (F:=F)))).topologicalClosure=⊤:=by
  classical
  have t:(coordAlgebra F).toSubalgebra.toSubmodule=span ℂ (range coordinate):=by
    apply adjoin_eq_span_of_subset
    refine .trans (fun x=>Submonoid.closure_induction (fun _=>id) ⟨0,coordinate_zero⟩ ?_) subset_span
    rintro _ _ _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨f+g,coordinate_add f g⟩
  have s:(coordAlgebra F).SeparatesPoints:=by
    intro x y h
    obtain ⟨i,p⟩:=Function.ne_iff.mp (fun e=>h (Subtype.ext e):x.val≠y.val)
    refine ⟨_,⟨coordinate i,subset_adjoin ⟨i,rfl⟩,rfl⟩,fun b=>p ?_⟩
    exact Subtype.ext b
  rw [←t]
  exact congrArg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (coordAlgebra F) s)

end Testing
end UV.PhotonLimit
