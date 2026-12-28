import UV.ZeroBoxChord

/-! Exclude the harmonic hyperplanes simultaneously. This uses the actual cut equations and Haar measure on the chosen continuous routing. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

theorem affine_null {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    [(volume : Measure X).IsAddHaarMeasure] (A : X →ₗ[ℝ] Spatial) (y : Spatial) (h : A≠0 ∨ y≠0) :
    ∀ᵐ x : X,A x ≠ y := by
  by_cases he : ∃ x,A x=y
  · obtain ⟨z,rfl⟩ := he
    have hn : A ≠ 0 := h.elim id (fun hz h₀ => hz (by rw [h₀];rfl))
    have hk : LinearMap.ker A≠⊤ := mt LinearMap.ker_eq_top.mp hn
    have ht : ∀ᵐ x : X,x ∉ LinearMap.ker A :=
      ae_iff.mpr (by simpa using Measure.addHaar_submodule volume (LinearMap.ker A) hk)
    filter_upwards [(measurePreserving_add_right (volume : Measure X) (-z)).quasiMeasurePreserving.ae ht]
      with x hx
    exact fun hz => hx (LinearMap.mem_ker.mpr (by rw [map_add,map_neg,hz,add_neg_cancel]))
  exact ae_of_all _ fun x hx => he ⟨x,hx⟩

open UV.SectorPlane.CTPacketGraph
variable {E : Type} {n : ℕ} [Fintype E] [DecidableEq E]
  (G : CTPacketGraph E n) (R : WilsonIncidenceBasis G.Row)

theorem ae_nonzero {b : Fin n → V} (hb : G.Nonexceptional b) :
    ∀ᵐ z : Chart R,∀ i,point (R.flow b z i) ≠ 0 := by
  apply ae_all_iff.mpr
  intro i
  by_cases hi : i ∈ R.tree
  · let e : R.tree := ⟨i,hi⟩
    obtain ⟨U,hU⟩ := pivot G R e
    filter_upwards [affine_null _ _ (cut_nonzero G R (e:=e) (U:=U) hU hb)] with z hz
    have hc := conservation G R (e:=e) (U:=U) hU b z
    intro h
    exact hz (by rw [hc,show point (R.flow b z e)=0 from h,smul_zero,zero_add])
  · let c : R.Chord := ⟨i,hi⟩
    obtain ⟨x,hx⟩ := has_spatial
    let A : Chart R →ₗ[ℝ] Spatial := spaceProjection.comp (LinearMap.proj c)
    have hn : A≠0 := fun ha => hx (show A (fun _ => x)=0 by rw [ha];rfl)
    filter_upwards [affine_null A 0 (Or.inl hn)] with z hz
    change point (R.flow b z c) ≠ 0
    rw [R.chord_flow]
    exact hz

end UV.BoxLimit