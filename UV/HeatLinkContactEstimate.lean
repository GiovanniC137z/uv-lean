import UV.HeatLinkContactRelative

/-! Every real mixed determinant contact at fixed mass and volume. The constant depends on order and geometry, uniformly in the real background, directions, charge and width up to one. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Contact

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop Periodic
open UV.HeatBulk.Variation UV.WilsonCharge
open scoped ComplexInnerProductSpace
open UV.CriticalWilson UV.CellSpectrum
variable {D : ChordFrame} {σ : ℝ} (hs : 0 < σ) (m e : ℝ)
variable {N : ℕ} {J : ℝ}

theorem unrestricted (S : List (Connection D.basis)) (B : Connection D.basis) (u : σ ≤ 1) :
    Along (mixed (weight D hs m e) S) B := by
  obtain ⟨J,j,h⟩ := common m D (S.length+1+2)
  exact (relative hs m e u j (S.length+1) (h hs u e)).mixed_along S (by omega) B

theorem marked (D : ChordFrame) (m : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ : ℝ} (hs : 0<σ), σ ≤ 1 → ∀ e
      (S : List (Connection D.basis)), S.length = n → ∀ F : Connection D.basis,
      |mixed (fun x : Connection D.basis => scalarDet D hs x.toField m e) S F| ≤
        C * scale e S * scalarDet D hs F.toField m e / σ^(5*n) := by
  obtain ⟨J,j,h⟩ := common m D (n+2)
  have p : 0 < charge (n+1) (J*(1+J)) :=
    zero_lt_one.trans_le (charge_ge (by positivity) _)
  refine ⟨charge (n+1) (J*(1+J))*Real.exp 2,by positivity,?_⟩
  intro σ hs h1 e S l F
  have a := (relative hs m e h1 j n (h hs h1 e)).mixed_bound S l.le F
  rw [rates,l,Real.norm_eq_abs] at a
  apply a.trans_eq
  unfold weight
  ring


end UV.SlabPhoton.Contact
