import UV.OpticalEndpointInfiniteRouting

/-! Spatial integrability for nonexceptional transfers, with the auxiliary coordinate removed by slicing. No constraint is placed on any physical photon frequency. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace ContinuousLoop

open UV.CommonSink UV.SectorPlane.CTPacketGraph
variable {E : Type} {n : ℕ} {A : E → Fin n → ℝ}
variable (G : CTPacketGraph E n) [Fintype E] [DecidableEq E] (R : WilsonIncidenceBasis G.Row)

open MeasureTheory.Measure

theorem peel {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X→ℝ} {a : ℝ} (ha : 0<a)
    (g : Integrable (fun x=>((a*f x:ℝ):ℂ)) μ) : Integrable f μ := by
  apply (g.re.const_mul a⁻¹).congr
  filter_upwards with x
  exact inv_mul_cancel_left₀ ha.ne' (f x)

theorem split_box {J : Type} (t : J→ℝ) (z : J→Spatial) :
    (fun j=>box J (t,z) j 0)=t ∧ space ∘ box J (t,z)=z :=
  ⟨funext fun j=>time_pack (t j) (z j),funext fun j=>space_pack (t j) (z j)⟩

def regular (b : Fin n→Spatial) := (∀ j, j∉G.marked → b j=0) ∧
    ∀ U : Finset (Fin n), ¬Disjoint U G.marked → (∑ j∈U,b j)≠0

omit [Fintype E] [DecidableEq E] in
theorem inject_regular {b : Fin n→Spatial} (hb : regular G b) : G.Nonexceptional (inject b) := by
  constructor
  · intro j hj
    rw [inject,hb.1 j hj]
    ext k;cases k using Fin.cases <;> simp [time_pack,pack_succ]
  · intro U hu
    simp_rw [show ∀ j,(orderedPhotonChart (inject b j)).2=b j from fun j=>space_pack _ _]
    exact hb.2 U hu

theorem fixed_integrable {h : ℝ} (hh : 0<h) {b : Fin n→Spatial} (hb : regular G b) :
    Integrable (routed G R h b) := by
  obtain ⟨C,m⟩:=G.fixed R (through_input E hh) {inject b} isCompact_singleton
    (by rintro _ rfl;exact inject_regular G hb)
  have i:=(m _ (mem_singleton _)).2.1
  haveI : IsAddHaarMeasure (volume : Measure (Dummy R × SpatialChart R)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Dummy R)) (volume : Measure (SpatialChart R))
  have u := pull (box R.Chord) (volume : Measure (Dummy R × SpatialChart R)) i
  obtain ⟨t,q⟩:=u.prod_right_ae.exists
  apply peel (dummy_pos G R (fun j=>inject b j 0) t)
  apply q.congr
  filter_upwards with z
  rw [split_weight,(split_box t z).1,(split_box t z).2,
    show space ∘ inject b=b from funext fun _=>space_pack _ _]

end ContinuousLoop

end UV.OpticalMoment
