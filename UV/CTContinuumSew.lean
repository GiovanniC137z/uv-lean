import UV.CTContinuumMarks
import UV.CTContinuumEdge
import UV.CTContinuumSpatial

/-! Reassemble the continuum graph before integration. Each occurrence
of a photon is a direction of a charged derivative. The two signed
end factors are extracted exactly once, including for a self-edge. -/
noncomputable section
open MeasureTheory Finset Set
namespace UV.SectorPlane.CTPacketGraph
open CTSew

variable {E : Type} [Fintype E] {n : ℕ} (G : CTPacketGraph E n)
    {v : ℝ} (g : GradedGaugeCutoff v) (a : ℝ) (line : E → CTPhoton)

def occurrence (q : E → OSFourSpace) (j : E × Bool) : ℝ :=
  (line j.1).mark g a (G.openEnd (if j.2 then G.dst j.1 else G.src j.1)) (q j.1) j.2

def denominator (line : E → CTPhoton) (q : E → OSFourSpace) : ℝ :=
  ∏ i, (line i).bare (q i)

def combined (q : E → OSFourSpace) : ℝ :=
  ∏ i, (line i).value g a (G.openEnd (G.src i)) (G.openEnd (G.dst i)) (q i)

theorem edge_product (q : E → OSFourSpace) :
    G.combined g a line q = denominator line q * ∏ j, G.occurrence g a line q j := by
  simp only [combined, CTPhoton.value_eq, Finset.prod_mul_distrib, denominator,
    Fintype.prod_prod_type, Fintype.prod_bool, occurrence, if_true, Bool.false_eq_true, if_false]
  ring

variable {Q Z S P K ι C O : Type*} [MeasurableSpace Q] [MeasurableSpace Z] [MeasurableSpace S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [DecidableEq K]
  [Fintype ι] [DecidableEq ι] [Fintype C] [Fintype O]

abbrev Label (T : Type*) [MeasurableSpace T] (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
    (E : Type) := Mark (CTJointObservation T P) E

def evaluate {T : Type*} [MeasurableSpace T] (X : ThinCurrentPlane) (s : T)
    (u : Label T P E) : Mark P E := (u.1,u.2.value X s)

variable (M : GradedMatterModel ι)
    (U : C → CTRootedSource (Q × S × Z) P K) (k : C → K) (X : C → ThinCurrentPlane)
    (x : C → List (Label (Q × S × Z) P E))
    (B : O → CTRootedSource (Q × S × Z) P K) (e : O → CTExternal ι (Q × S × Z) P K)
    (y : O → List (Mark P E)) (r : C → Q × S × Z → ℝ)

def bare (param : Q) (test : Z → ℂ) (q : Z → E → OSFourSpace) :=
  let f := fun z => G.occurrence g a line (q z)
  UV.wilsonJointFactors (fun t : S × Z => (test t.2 * (denominator line (q t.2) : ℂ)) *
    ∏ j, ((B j).action M.rooted).openRow
      (tagged (e j) ((y j).map (direction (f t.2)))) (param,t))
    (fun i t p => (U i).bareCoefficient M.rooted M.mass
      (((x i).map (evaluate (X i) (param,t))).map (direction (f t.2)))
      (k i) (X i) (param,t) p (r i (param,t)))

/-- Identity of the two integrands, with the unmodified bare propagators
on the left. Interpolation, root and packet variables are arbitrary here. -/
theorem bare_eq (hI : ∀ i s, r i s ∈ Icc (0:ℝ) 1)
    (he : ∀ s, allEnds (fun i => (x i).map (evaluate (X i) s)) y)
    (param : Q) (test : Z → ℂ) (q : Z → E → OSFourSpace) :
    G.bare g a line M U k X x B e y r param test q =
      ctChargedGraph M U k X (fun i => (x i).map Prod.snd) B
        (fun j => tagged (e j) ((y j).map Prod.snd)) r param
        (fun z => test z * (G.combined g a line (q z) : ℂ)) := by
  funext z
  simp only [bare, ctChargedGraph, UV.wilsonJointFactors, open_scaled]
  conv_lhs =>
    rhs
    arg 2
    ext i
    rw [closed_scaled M (U i) (k i) (X i) (param,z.1) (z.2 i) (hI i _)]
  simp only [prod_mul_distrib, edge_product, ← end_product (he (param,z.1)),
    Complex.ofReal_mul, Complex.ofReal_prod]
  simp only [List.map_map, Function.comp_def, evaluate]
  ring


open scoped SchwartzMap
open UV.CommonSink
variable [DecidableEq E] (R : WilsonIncidenceBasis G.Row) [Nonempty ι]

/-- Fixed spatial transfers, with no restriction on the carrier
frequencies of the injections. The graph has the original propagators
and the measured directions in the differentiated charged factors. -/
theorem bare_spatial (hv : 0<v) (ha : 0<a)
    (T : Set (Fin n → Spatial)) (hc : IsCompact T)
    (hn : ∀ b ∈ T, ∀ L : Finset (Fin n), ¬Disjoint L G.marked → (∑ j ∈ L, b j) ≠ 0)
    (U : C → CTRootedSource (Q × S × Chart R) P K) (k : C → K) (X : C → ThinCurrentPlane)
    (x : C → List (Label (Q × S × Chart R) P E))
    (B : O → CTRootedSource (Q × S × Chart R) P K) (e : O → CTExternal ι (Q × S × Chart R) P K)
    (y : O → List (Mark P E)) (he : ∀ s, allEnds (fun i => (x i).map (evaluate (X i) s)) y)
    (r : C → Q × S × Chart R → ℝ) (hr : ∀ i, Measurable (r i))
    (hI : ∀ i s, r i s ∈ Icc (0:ℝ) 1) (μ : Measure S) [IsFiniteMeasure μ] :
    let ν := (μ.prod (volume : Measure (Chart R))).prod
      (Measure.pi fun _ : C => (volume : Measure RootMomentum))
    ∃ A : ℝ, ∀ param (b : Fin n → OSFourSpace), (fun j => (orderedPhotonChart (b j)).2) ∈ T →
      let F := G.bare g a line M U k X x B e y r param (fun _ => 1) (R.flow b)
      Integrable F ν ∧ (∫ z, ‖F z‖ ∂ν) ≤ A := by
  intro ν
  obtain ⟨A,h⟩ := G.spatial_uniform R g line M hv ha T hc hn U k X (fun i => (x i).map Prod.snd)
    B (fun j => tagged (e j) ((y j).map Prod.snd)) r hr hI μ
  refine ⟨A,fun param b hb => ?_⟩
  simp only [G.bare_eq g a line M U k X x B e y r hI he, one_mul]
  exact h param b hb

/-- The original routed packet integral, including exceptional transfers.
The same two-end counting and sign identity holds at each packet argument. -/
theorem bare_packet {J : Type} [Fintype J] (hv : 0<v) (ha : 0<a)
    {a₀ : (J → OSFourSpace) → G.Transfers} (ha₀ : Measurable a₀)
    (ψ : 𝓢(G.Transfers × (J → OSFourSpace),ℂ))
    (U : C → CTRootedSource (Q × S × G.PacketSpace R J) P K) (k : C → K) (X : C → ThinCurrentPlane)
    (x : C → List (Label (Q × S × G.PacketSpace R J) P E))
    (B : O → CTRootedSource (Q × S × G.PacketSpace R J) P K)
    (e : O → CTExternal ι (Q × S × G.PacketSpace R J) P K)
    (y : O → List (Mark P E)) (he : ∀ s, allEnds (fun i => (x i).map (evaluate (X i) s)) y)
    (r : C → Q × S × G.PacketSpace R J → ℝ) (hr : ∀ i, Measurable (r i))
    (hI : ∀ i s, r i s ∈ Icc (0:ℝ) 1) (μ : Measure S) [IsFiniteMeasure μ] :
    let ν := (μ.prod (volume : Measure (G.PacketSpace R J))).prod
      (Measure.pi fun _ : C => (volume : Measure RootMomentum))
    ∀ param, Integrable (G.bare g a line M U k X x B e y r param
      (fun z => ψ (z.2.1,z.1)) (fun z => R.flow (G.injection (z.2.1 + a₀ z.1)) z.2.2)) ν := by
  intro ν param
  rw [G.bare_eq g a line M U k X x B e y r hI he]
  exact G.packet_charged R g line M hv ha ha₀ ψ U k X (fun i => (x i).map Prod.snd)
    B (fun j => tagged (e j) ((y j).map Prod.snd)) r hr hI μ param

end UV.SectorPlane.CTPacketGraph
