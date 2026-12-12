import UV.RadFinishCurrent
import UV.RadFinishFourier
import UV.RadFinishDensity
import UV.RadFinishRadial
import UV.RadFinishSupport
import UV.RadFinishCollar
import UV.RadFinishSpin

/-! Exact moving-depth pair threshold at zero electric coupling.

* The free normal datum is the closed Friedrichs form in unweighted
  sine × periodic Fourier coordinates. The spatial datum is the full
  reciprocal torus, including the origin. No spectral estimates for the
  interacting Hamiltonian, finite occupation cutoff, or angular projection
  enter the hypotheses.
* The form norm shift T.L is subtracted from every physical eigenvalue.
  Compression is justified by the raw particle/hole decomposition and
  the exact kinetic and marked matrix element formulas.
* The transverse current result concerns its spectral support, for
  arbitrary marked matrix elements. It asserts no finiteness of a
  coincident-time current norm. A current matrix element defined by
  passage from finite sums is treated by its weak defining limit.
-/

noncomputable section
open Set Real Filter MeasureTheory
open scoped ComplexInnerProductSpace Topology ENNReal
namespace UV.RadFinish
open SectorPlane

variable {V X I N : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [MeasurableSpace X] {μ : Measure X}
  {S : Slots I} {R : Normal N μ} {P : Hop S R} [DecidableEq I]

namespace Shift
variable {m : ℝ} {T : Shift P}

/-- The ground state, its variational comparison in every block, the
neutral momentum fiber, transverse-current spectral support and the
spectrum with any free-photon occupations. -/
structure Result (G : T.Ground m) : Prop where
  vacuum : (Block.empty (I:=I)).charge = 0 ∧ Block.empty.momentum S = 0 ∧
    ‖(T.block m Block.empty).J G.vac‖ = 1 ∧
    T.physical m Block.empty G.vac = G.E-T.L
  atom : ∃ z : T.Levels m, z.1.charge = 0 ∧ z.1.momentum S = 0 ∧ G.gap z = 0
  chart : ∀ B, Set.range (T.physicalMap m B) = (B.rows N : Set (Pair I N))
  floor : ∀ (B : Block I) (x : B.rows N),
    (G.E-T.L+B.energy S m)*‖(T.block m B).J x‖^2 ≤ T.physical m B x
  threshold : ∀ (p : Spatial), p ≠ 0 → ∀ v : Wave (T.Levels m),
    (∀ z, v z ≠ 0 → z.1.charge = 0 ∧ z.1.momentum S = p) →
    Summable (fun z => G.gap z * ‖v z‖^2) →
    √(‖p‖^2+4*m^2) * ‖v‖^2 ≤ ∑' z, G.gap z * ‖v z‖^2
  spectral : ∀ {p : Spatial}, p ≠ 0 → G.neutralSpectrum p ⊆ Ici (√(‖p‖^2+4*m^2))
  cone : G.photonSpectrum ⊆ {q : Spatial × ℝ | ‖q.1‖ ≤ q.2}
  current : ∀ (p : Spatial), p ≠ 0 → ∀ (v : T.Levels m → ℂ)
    {A D : Type} (l : Filter A) [l.NeBot] (s : A → Finset D)
    (moves : D → Term I) (c : T.Levels m → D → ℂ),
    (∀ z, Tendsto (fun a => ∑ i ∈ s a, T.element m p (c z i) z (moves i)) l (𝓝 (v z))) →
    G.spectral v (Iio (√(‖p‖^2+4*m^2))) = 0
  photons : ∀ z : T.Levels m, ∀ {n : ℕ} (k : Fin n → Spatial),
    ‖z.1.momentum S + ∑ j, k j‖ ≤ G.gap z + ∑ j, ‖k j‖

theorem result (hm : 0 < m) (G : T.Ground m) : Result G where
  vacuum := G.vacuum
  atom := G.vacuum_atom
  chart := fun B => T.chart_range m B
  spectral := G.closed_fiber hm
  cone := G.closed_cone
  floor := fun B => G.energy_floor B
  threshold := G.fiber hm
  current := G.current hm
  photons := G.forward

end Shift

def Exact (P : Hop S R) (m : ℝ) : Prop := ∃ (T : Shift P) (G : T.Ground m), Shift.Result G

theorem exact_of_hop [Nonempty N] (P : Hop S R) {m : ℝ} (hm : 0 < m) : Exact P m := by
  obtain ⟨T⟩ := shift_exists P
  obtain ⟨G⟩ := T.ground_exists m
  exact ⟨T,G,Shift.result hm G⟩

/-- The basepoint integral in the cubic chart is evaluated directly.
The remaining coefficient may include arbitrary angular overlaps,
transverse polarizations and spin or link weights. -/
def BoxExact {s : ℕ} {d : ℝ} {hd : 0 < d} (P : Hop (torus s hd) R) (m : ℝ) : Prop :=
  ∃ (T : Shift P) (G : T.Ground m), Shift.Result G ∧
    ∀ {D : Type} (p : OrderedHopWinding), p ≠ 0 → ∀ (move : D → Term (Index s))
      (c : T.Levels m → D → ℂ),
      G.spectral (fun z => ∑' j, T.marked m p move c z j)
        (Iio (√(‖momentum d p‖^2+4*m^2))) = 0

theorem box_of_hop [Nonempty N] {s : ℕ} {d : ℝ} {hd : 0 < d} (P : Hop (torus s hd) R)
    {m : ℝ} (hm : 0 < m) : BoxExact P m := by
  obtain ⟨T,G,h⟩ := exact_of_hop P hm
  exact ⟨T,G,h,Shift.marked_support G hm⟩

/-- Both the two-spin and single scalar cases, for any finite real
strength and any angular character, on the full cubic torus. -/
theorem carrier_blocked (C : Collar V μ) {d m : ℝ} (hd : 0 < d)
    (hm : 0 < m) (g : ℝ) (θ : X → ℝ) (hθ : Measurable θ) (ℓ : ℤ) :
    BoxExact (isotropic (torus 2 hd) C.normal g θ hθ ℓ) m ∧
    BoxExact (scalar (torus 1 hd) C.normal g θ hθ ℓ) m := by
  letI := C.inhabited
  exact ⟨box_of_hop _ hm, box_of_hop _ hm⟩

end UV.RadFinish
