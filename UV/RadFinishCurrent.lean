import UV.RadFinishSpectrum

/-! The four possible bilinears in a transverse current Fourier coefficient.
In the initial all-unblocked eigenvector each raw ket has the form (s,s).
For a nonzero Fourier mode, each contributing term can be indexed by the
paired spectators d and the two distinct active slots i,j. The spin,
polarization, normal and Wilson matrix elements may have arbitrary values.
Nothing about positivity or energy support is imposed on those coefficients. -/

noncomputable section
open Set Real Filter MeasureTheory
open scoped ComplexInnerProductSpace Topology ENNReal
namespace UV.RadFinish
open SectorPlane

variable {I N X : Type} [MeasurableSpace X] {μ : Measure X}
  {S : Slots I} {R : Normal N μ} {P : Hop S R} [DecidableEq I]

inductive Kind
  | create | particle | hole | annihilate

structure Term (I : Type) where
  i : I
  j : I
  d : Finset I
  hi : i ∉ d
  hj : j ∉ d
  kind : Kind

namespace Term
variable (t : Term I)

def source := match t.kind with
  | .create => t.d
  | .particle => insert t.j t.d
  | .hole => insert t.i t.d
  | .annihilate => insert t.i (insert t.j t.d)

def act (s : Raw I) : Raw I := match t.kind with
  | .create => (insert t.i s.1, insert t.j s.2)
  | .particle => (insert t.i (s.1.erase t.j), s.2)
  | .hole => (s.1,insert t.j (s.2.erase t.i))
  | .annihilate => (s.1.erase t.j,s.2.erase t.i)

def final := t.act (t.source,t.source)
def destination := Block.split t.final

theorem end_states (h : t.i ≠ t.j) : t.final = (insert t.i t.d,insert t.j t.d) := by
  unfold final act source
  cases t.kind <;> simp [t.hi,t.hj,h,
    Finset.erase_insert_of_ne h]

omit [DecidableEq I] in
def transfer (S : Slots I) := S.k t.i - S.k t.j

theorem quantum (S : Slots I) (h : t.transfer S ≠ 0) :
    t.destination.charge = 0 ∧ t.destination.momentum S = t.transfer S := by
  have hn : t.i ≠ t.j := by
    intro he
    simp [transfer,he] at h
  let B : Block I := ⟨{t.i},{t.j},by simp [hn]⟩
  have hd : B.allowed t.d := by
    intro i hi
    simp only [B,Finset.mem_singleton]
    exact ⟨fun h => t.hi (h ▸ hi), fun h => t.hj (h ▸ hi)⟩
  have he : t.final = B.occupied t.d := by
    rw [t.end_states hn]
    simp [B,Block.occupied]
  rw [destination,he,(B.split_occupied t.d hd).1]
  simp [B,Block.charge,Block.momentum,transfer]

end Term

namespace Shift
variable (T : Shift P) (m : ℝ)

/-- A routed marked matrix element. Matching the destination with the
outgoing block is simply the direct-sum inner product. -/
def element (p : Spatial) (c : ℂ) (z : T.Levels m) (t : Term I) : ℂ := by
  classical
  exact if t.transfer S = p ∧ t.destination = z.1 then c else 0

theorem element_quantum {p : Spatial} (hp : p ≠ 0) {c : ℂ} (z : T.Levels m) (t : Term I)
    (h : T.element m p c z t ≠ 0) : z.1.charge = 0 ∧ z.1.momentum S = p := by
  classical
  have ht : t.transfer S = p ∧ t.destination = z.1 := by
    by_contra h'
    exact h (if_neg h')
  rw [← ht.2,← ht.1]
  exact t.quantum S (ht.1 ▸ hp)

namespace Ground
variable {T m} (G : T.Ground m)

/-- Spectral support of the marked current. Arbitrary finite sums and
their weak limits in matrix elements are covered, including restrictions
or sums over polarization and all angular transitions. -/
theorem current (hm : 0 < m) (p : Spatial) (hp : p ≠ 0)
    (v : T.Levels m → ℂ) {A D : Type} (l : Filter A) [l.NeBot]
    (s : A → Finset D) (moves : D → Term I) (c : T.Levels m → D → ℂ)
    (hv : ∀ z, Tendsto (fun a => ∑ i ∈ s a, T.element m p (c z i) z (moves i)) l (𝓝 (v z))) :
    G.spectral v (Iio (√(‖p‖^2+4*m^2))) = 0 := by
  apply G.support hm p hp
  intro z hz
  by_contra h
  apply hz
  have he (i : D) : T.element m p (c z i) z (moves i) = 0 :=
    by_contradiction fun hi => h (T.element_quantum m hp z _ hi)
  have e := hv z
  simp only [he,Finset.sum_const_zero] at e
  exact tendsto_nhds_unique e tendsto_const_nhds

end Ground
end Shift
end UV.RadFinish
