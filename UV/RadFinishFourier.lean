import UV.RadFinishCurrent
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! External Wilson-link Fourier coefficient from the actual basepoint
integral. All dependence on displacement, spin, the transverse unit vector,
the normal point, the line parameter and the two wave functions can be left
inside the remaining coefficient. Haar integration fixes the transfer. -/
noncomputable section
open Set Real Filter MeasureTheory
open scoped ComplexConjugate Topology ENNReal
namespace UV.RadFinish
open SectorPlane UnitAddTorus

abbrev Index (s : ℕ) := OrderedHopWinding × Fin s
abbrev Box := UnitAddTorus (Fin 3)

attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {X N : Type} [MeasurableSpace X] {μ : Measure X} {R : Normal N μ} {s : ℕ}
  {d m : ℝ} {hd : 0 < d} {P : Hop (torus s hd) R} {T : Shift P}

def momentum (d : ℝ) (p : OrderedHopWinding) :=
  orderedTorusMomentum (fun _ => d) p

def markIntegral (p : OrderedHopWinding) (t : Term (Index s)) (c : ℂ) :=
  ∫ x : Box, (mFourier p x * mFourier t.j.1 x * conj (mFourier t.i.1 x)) * c

theorem routing (p : OrderedHopWinding) (t : Term (Index s)) (c : ℂ) :
    markIntegral p t c = (if t.i.1 = p+t.j.1 then 1 else 0)*c := by
  unfold markIntegral
  simp_rw [← mFourier_add]
  rw [integral_mul_const]
  exact congrArg (· * c) ((ContinuousMap.inner_toLp volume
    (mFourier t.i.1) (mFourier (p+t.j.1))).symm.trans
    (orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier t.i.1 (p+t.j.1)))

theorem transfer_integral (hd : 0 < d) (p : OrderedHopWinding) (t : Term (Index s)) (c : ℂ)
    (h : markIntegral p t c ≠ 0) : t.transfer (torus s hd) = momentum d p := by
  have he : t.i.1 = p+t.j.1 := by
    by_contra hh
    simp [routing,hh] at h
  ext i
  change d*(t.i.1 i:ℝ) - d*(t.j.1 i:ℝ) = d*(p i:ℝ)
  rw [he,Pi.add_apply,Int.cast_add]
  ring

theorem momentum_ne_zero (hd : 0 < d) {p : OrderedHopWinding} (hp : p ≠ 0) :
    momentum d p ≠ 0 :=
  norm_pos_iff.mp (hd.trans_le (ordered_torus_gap hd (fun _ => le_rfl) hp))

namespace Shift

/-- The coefficient includes both the creation and annihilation marks
and both diagonal marks. D allows any additional summation labels. -/
def marked {D : Type} (T : Shift P) (m : ℝ) (p : OrderedHopWinding)
    (move : D → Term (Index s)) (c : T.Levels m → D → ℂ) (z : T.Levels m) (j : D) : ℂ := by
  classical
  exact if (move j).destination = z.1 then markIntegral p (move j) (c z j) else 0

theorem marked_support {D : Type} (G : T.Ground m) (hm : 0 < m)
    (p : OrderedHopWinding) (hp : p ≠ 0) (move : D → Term (Index s))
    (c : T.Levels m → D → ℂ) :
    G.spectral (fun z => ∑' j, T.marked m p move c z j)
      (Iio (√(‖momentum d p‖^2+4*m^2))) = 0 := by
  classical
  have hn := momentum_ne_zero hd hp
  apply G.support hm _ hn
  intro z hz
  by_contra h
  apply hz
  refine Eq.trans (tsum_congr ?_) (tsum_zero : (∑' _: D, (0:ℂ))=0)
  intro j
  rw [marked]
  split_ifs with he
  · by_contra hm'
    have ht := transfer_integral hd p (move j) (c z j) hm'
    obtain ⟨hc,hp'⟩ := (move j).quantum (torus s hd) (ht ▸ hn)
    exact h (by rw [←he]; exact ⟨hc,hp'.trans ht⟩)
  · rfl

end Shift
end UV.RadFinish
