import UV.CTPacketSchwartz
import UV.CTPhotonCharged

/-! Joint continuum bare coefficients at arbitrary finite hopping
and electric order. The open chain contains the two external slot
vectors and reduced endpoint phases. Each closed component uses the
normalized local logarithm, with all its photon observations. The
carrier integration here is over the continuum in all four entries. -/

noncomputable section
open Set Submodule MeasureTheory UV.CommonSink
open scoped Topology

namespace UV.SectorPlane
namespace CTPacketGraph
variable {E : Type} {n : ℕ} (G : CTPacketGraph E n)

open scoped SchwartzMap

variable [Fintype E] [DecidableEq E] (R : WilsonIncidenceBasis G.Row)
  {Q S P K ι C O : Type*} [MeasurableSpace Q] [MeasurableSpace S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [DecidableEq K]
  [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype C] [Fintype O]
  {v a : ℝ} (g : GradedGaugeCutoff v) (line : E → CTPhoton)
  (M : GradedMatterModel ι)

/-- A common bound on any compact family of nonexceptional
injections. The parameter y may encode every unintegrated momentum,
polarization and source label in the chosen coefficient. -/
theorem fixed_charged (hv : 0<v) (ha : 0<a)
    (T : Set (Fin n → OSFourSpace)) (hc : IsCompact T) (hn : ∀ b ∈ T, G.Nonexceptional b)
    (U : C → CTRootedSource (Q × S × Chart R) P K) (k : C → K) (X : C → ThinCurrentPlane)
    (marks : C → List (CTJointObservation (Q × S × Chart R) P))
    (B : O → CTRootedSource (Q × S × Chart R) P K) (e : O → CTExternal ι (Q × S × Chart R) P K)
    (r : C → Q × S × Chart R → ℝ) (hr : ∀ i, Measurable (r i))
    (hI : ∀ i s, r i s ∈ Icc (0:ℝ) 1) (μ : Measure S) [IsFiniteMeasure μ] :
    let ν := (μ.prod (volume : Measure (Chart R))).prod
      (Measure.pi fun _ : C => (volume : Measure RootMomentum))
    ∃ A : ℝ, ∀ y b, b ∈ T →
      let F := ctChargedGraph M U k X marks B e r y
        (G.weight R (fun i => (line i).value g a) b)
      Integrable F ν ∧ (∫ z, ‖F z‖ ∂ν) ≤ A := by
  intro ν
  obtain ⟨A,h⟩ := G.fixed R (CTPhoton.packet_input g line hv ha) T hc hn
  obtain ⟨D,hD,hj⟩ := ct_charged_weight M U k X marks B e r hr hI μ volume
  refine ⟨A*D,fun y b hb => ?_⟩
  obtain ⟨hm,hi,hd⟩ := h b hb
  have ht := hj y _ hm hi
  exact ⟨ht.1,ht.2.trans (mul_le_mul_of_nonneg_right hd hD)⟩

/-- Joint Schwartz packet, including the exceptional transfer sets.
The shift a₀ of each distinguished external momentum can be any
measurable function of all the remaining external momenta. This
includes the signed sum of the other legs at that mark. -/
theorem packet_charged {J : Type} [Fintype J] (hv : 0<v) (ha : 0<a)
    {a₀ : (J → OSFourSpace) → G.Transfers} (ha₀ : Measurable a₀)
    (ψ : 𝓢(G.Transfers × (J → OSFourSpace),ℂ))
    (U : C → CTRootedSource (Q × S × G.PacketSpace R J) P K) (k : C → K) (X : C → ThinCurrentPlane)
    (marks : C → List (CTJointObservation (Q × S × G.PacketSpace R J) P))
    (B : O → CTRootedSource (Q × S × G.PacketSpace R J) P K)
    (e : O → CTExternal ι (Q × S × G.PacketSpace R J) P K)
    (r : C → Q × S × G.PacketSpace R J → ℝ) (hr : ∀ i, Measurable (r i))
    (hI : ∀ i s, r i s ∈ Icc (0:ℝ) 1) (μ : Measure S) [IsFiniteMeasure μ] :
    let ν := (μ.prod (volume : Measure (G.PacketSpace R J))).prod
      (Measure.pi fun _ : C => (volume : Measure RootMomentum))
    ∀ y, Integrable (ctChargedGraph M U k X marks B e r y
      (G.packetWeight R (fun i => (line i).value g a) a₀ ψ)) ν := by
  intro ν y
  classical
  haveI : SFinite ((volume : Measure G.Transfers).prod (volume : Measure (Chart R))) :=
    Measure.prod.instSFinite (μ := (volume : Measure G.Transfers)) (ν := (volume : Measure (Chart R)))
  haveI : SFinite (volume : Measure (G.PacketSpace R J)) := by
    rw [Measure.volume_eq_prod,Measure.volume_eq_prod G.Transfers (Chart R)]
    exact Measure.prod.instSFinite (μ := (volume : Measure (J → OSFourSpace)))
      (ν := (volume : Measure G.Transfers).prod (volume : Measure (Chart R)))
  obtain ⟨hm,hi⟩ := G.packet R (CTPhoton.packet_input g line hv ha) ha₀ ψ
  obtain ⟨_,_,h⟩ := ct_charged_weight M U k X marks B e r hr hI μ volume
  exact (h y _ hm hi).1

end CTPacketGraph
end UV.SectorPlane
