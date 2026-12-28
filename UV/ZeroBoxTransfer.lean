import UV.ZeroBoxNull
import UV.ZeroBoxMotion
import UV.CTPacketSchwartz

/-! A random marked transfer misses all exceptional hyperplanes simultaneously. This will be used only in the continuum variables under a packet integral. Individual lattice samples are allowed on exceptional sets. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open UV.SectorPlane.CTPacketGraph
variable {E : Type} {n : ℕ} [Fintype E] [DecidableEq E]
  (G : CTPacketGraph E n) (R : WilsonIncidenceBasis G.Row)

def externalMap (U : Finset (Fin n)) : G.Transfers →ₗ[ℝ] Spatial where
  toFun x := ∑ j∈U,point (G.injection x j)
  map_add' x y := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ G.marked
    · simp only [injection,dif_pos hi,Pi.add_apply]
      exact map_add spaceProjection _ _
    · simp [injection,hi,show point 0=0 from map_zero spaceProjection]
  map_smul' t x := by
    rw [RingHom.id_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ G.marked
    · simp only [injection,dif_pos hi,Pi.smul_apply]
      exact map_smul spaceProjection _ _
    · simp [injection,hi,show point 0=0 from map_zero spaceProjection]

omit [Fintype E] [DecidableEq E] in
theorem external_nonzero (U : Finset (Fin n)) (hu : ¬ Disjoint U G.marked) :
    externalMap G U ≠ 0 := by
  obtain ⟨i,hi,hj⟩ := Finset.not_disjoint_iff.mp hu
  obtain ⟨v,hv⟩ := has_spatial
  let x : G.Transfers := fun j => if j.val=i then v else 0
  have h (j : Fin n) : G.injection x j = if j=i then v else 0 := by
    by_cases he : j=i
    · subst j; simp [injection,hj,x]
    · simp [injection,x,he]
  have he : externalMap G U x = point v := by
    change (∑ j∈U,point (G.injection x j)) = _
    rw [Finset.sum_eq_single_of_mem i hi,h,if_pos rfl]
    intro j _ hji
    rw [h,if_neg hji]
    exact map_zero spaceProjection
  exact fun hz => hv (he.symm.trans (by rw [hz];rfl))

omit [Fintype E] [DecidableEq E] in
theorem generic_injection : ∀ᵐ x : G.Transfers,G.Nonexceptional (G.injection x) := by
  classical
  have h : ∀ᵐ x : G.Transfers,∀ U : Finset (Fin n),¬Disjoint U G.marked →
      externalMap G U x ≠ 0 := by
    apply ae_all_iff.mpr
    intro U
    by_cases he : Disjoint U G.marked
    · exact ae_of_all _ fun _ h => (h he).elim
    exact (affine_null (externalMap G U) 0 (Or.inl (external_nonzero G U he))).mono
      (fun _ hu _ => hu)
  filter_upwards [h] with x hx
  exact ⟨fun i hi => by simp [injection,hi],hx⟩

omit [Fintype E] [DecidableEq E] in
theorem injection_cont : Continuous G.injection := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ G.marked
  · simp only [injection,dif_pos hi]
    exact continuous_apply _
  · simp [injection,hi,continuous_const]

theorem generic_free : ∀ᵐ x : G.Free R,∀ i,point (R.flow (G.injection x.1) x.2 i) ≠ 0 := by
  have hc (i) : Continuous (fun x : G.Free R => point (R.flow (G.injection x.1) x.2 i)) :=
    spatial_continuous.comp ((flow_cont R i).comp
      (((injection_cont G).comp continuous_fst).prodMk continuous_snd))
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · filter_upwards [generic_injection G] with x hx
    exact ae_nonzero G R hx
  rw [setOf_forall]
  exact MeasurableSet.iInter fun i => (measurableSet_eq_fun (hc i).measurable
    measurable_const).compl

end UV.BoxLimit