import UV.RadFinishBlocked
import UV.RadFinishTorus

/-! The complete family of block eigenstates. The lower bound holds on the
whole fiber form domain, as well as on every spectral measure. The photon
index counts quanta, so repeated momenta and either polarization are allowed. -/

noncomputable section
open Set Real Filter MeasureTheory
open scoped ComplexInnerProductSpace ComplexConjugate Topology ENNReal
namespace UV.RadFinish
open SectorPlane RevisionPairThreshold

variable {I N X : Type} [MeasurableSpace X] {μ : Measure X}
  {S : Slots I} {R : Normal N μ} {P : Hop S R} [DecidableEq I]

theorem Form.shifted_level {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : Form V H) (f : V → ℝ) (c : ℝ)
    (hf : ∀ x, f x = F.energy x + c*‖F.J x‖^2) (i : F.levels.ι) :
    ∃ x, F.J x = F.levels.basis i ∧ ‖F.J x‖ = 1 ∧ f x = (F.levels.invEnergy i)⁻¹+c := by
  obtain ⟨x,hx,h₁,h₂⟩ := F.energy_of_level i
  exact ⟨x,hx,h₁, by rw [hf,h₁,h₂,one_pow,mul_one]⟩

namespace Shift
variable (T : Shift P) (m : ℝ)

abbrev Levels := Σ B : Block I, (T.block m B).levels.ι

def level (z : T.Levels m) :=
  ((T.block m z.1).levels.invEnergy z.2)⁻¹ + (z.1.energy S m-T.L)

namespace Ground
variable {T m} (G : T.Ground m)

def gap (z : T.Levels m) := T.level m z - (G.E-T.L)

theorem lower_level (z : T.Levels m) : z.1.energy S m ≤ G.gap z := by
  have h : G.E ≤ ((T.block m z.1).levels.invEnergy z.2)⁻¹ :=
    (T.base m).curve_lower _ _ G.lower z.2
  unfold gap level
  linarith

theorem lower_pair (hm : 0 < m) (z : T.Levels m) (hc : z.1.charge = 0)
    (hp : z.1.momentum S ≠ 0) :
    √(‖z.1.momentum S‖^2+4*m^2) ≤ G.gap z :=
  (z.1.threshold S hm hc hp).trans (G.lower_level z)

theorem lower_form (hm : 0 < m) (B : Block I) (hc : B.charge = 0)
    (hp : B.momentum S ≠ 0) (x : B.rows N) :
    (G.E-T.L+√(‖B.momentum S‖^2+4*m^2))*‖(T.block m B).J x‖^2 ≤ T.physical m B x :=
  (mul_le_mul_of_nonneg_right (add_le_add_left (B.threshold S hm hc hp) _)
    (sq_nonneg _)).trans (G.energy_floor B x)

/-- Spectral-coordinate form inequality for arbitrary superpositions in
the momentum fiber. No truncation on the angular or occupation labels. -/
theorem fiber (hm : 0 < m) (p : Spatial) (hp : p ≠ 0)
    (v : Wave (T.Levels m))
    (hf : ∀ z, v z ≠ 0 → z.1.charge = 0 ∧ z.1.momentum S = p)
    (he : Summable fun z => G.gap z * ‖v z‖^2) :
    √(‖p‖^2+4*m^2) * ‖v‖^2 ≤ ∑' z, G.gap z * ‖v z‖^2 := by
  refine hasSum_le ?_ ((sq_coords v).mul_left _) he.hasSum
  intro z
  by_cases hz : v z = 0
  · simp [hz]
  obtain ⟨hc,hp'⟩ := hf z hz
  have h := G.lower_pair hm z hc (hp' ▸ hp : z.1.momentum S ≠ 0)
  rw [hp'] at h
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

/-- Energy and momentum add in the free transverse photon tensor factor. -/
theorem forward (z : T.Levels m) {n : ℕ} (k : Fin n → Spatial) :
    ‖z.1.momentum S + ∑ j, k j‖ ≤ G.gap z + ∑ j, ‖k j‖ :=
  add_free_photons_preserves_forward_cone _ k (fun j => ‖k j‖) _ _
    ((z.1.cone S m).trans (G.lower_level z)) (fun _ _ => le_rfl)

def spectral (v : T.Levels m → ℂ) : Measure ℝ :=
  Measure.sum (fun z => ENNReal.ofReal (‖v z‖^2) • Measure.dirac (G.gap z))

theorem support (hm : 0 < m) (p : Spatial) (hp : p ≠ 0)
    (v : T.Levels m → ℂ)
    (hf : ∀ z, v z ≠ 0 → z.1.charge = 0 ∧ z.1.momentum S = p) :
    G.spectral v (Iio (√(‖p‖^2+4*m^2))) = 0 := by
  rw [spectral,Measure.sum_apply _ measurableSet_Iio]
  apply ENNReal.tsum_eq_zero.mpr
  intro z
  by_cases hz : v z = 0
  · simp [hz]
  obtain ⟨hc,hp'⟩ := hf z hz
  have h := G.lower_pair hm z hc (hp' ▸ hp : z.1.momentum S ≠ 0)
  rw [hp'] at h
  simp [Measure.smul_apply,Measure.dirac_apply',measurableSet_Iio,not_lt.mpr h]

end Ground
end Shift
end UV.RadFinish
