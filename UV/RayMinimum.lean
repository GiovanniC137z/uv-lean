import UV.RaySharp
import UV.RayRank

/-! Equality and positivity for the actual variational minimum, using a finite set described entirely by ranks. -/

noncomputable section
open Filter Set Real MeasureTheory
open scoped Topology RealInnerProductSpace Pointwise
namespace UV.RayMargin
variable {ι : Type*} [Fintype ι] {L : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin L)
local notation "K" => EuclideanSpace ℝ (Fin L × Fin 4)


open UV.FurtherResidual

theorem margin [Nonempty (Fin L)] (C : Matrix ι (Fin L) ℝ)
    (hc : faithful (rows C)) (h : ι → ℝ) :
    let values := g (rows C) h '' directions (rows C)
    values.Finite ∧ values.Nonempty ∧
    (0<linearMargin C h ↔ 0<sInf values) ∧
    (0≤sInf values → linearMargin C h=sInf values) := by
  intro values
  obtain ⟨v,hv,hmin,H,_,hl⟩ := exact_test C hc h
  have he : sInf values = g (rows C) h v := by
    apply IsLeast.csInf_eq
    refine ⟨⟨v,hv,rfl⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hmin x hx
  rw [he]
  refine ⟨(directions_finite _).image _,⟨_,v,hv,rfl⟩,⟨?_,fun ha => ?_⟩,fun ha => (hl ha).1.csInf_eq⟩
  · have hs : Continuous (score C h) := by
      unfold score
      fun_prop
    obtain ⟨hn,he'⟩ := H _ (e_unit 0)
    have hle : linearMargin C h ≤ g (rows C) h v :=
      csInf_le ((isCompact_sphere (0:K) 1).image hs).bddBelow
        ⟨_,mem_sphere_zero_iff_norm.mpr hn,he'⟩
    exact fun hpos => hpos.trans_le hle
  · exact ha.trans_eq (hl ha.le).1.csInf_eq.symm

end UV.RayMargin
