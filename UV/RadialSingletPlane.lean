import UV.RadialSingletNeumann
import UV.RadialSingletLattice
import UV.ContinueWilsonSectorModes

/-! The neutral curvature comparison on the chosen affine sector plane.
Intrinsic torus coordinates have period 2π; the positive scale c in the
heat trace absorbs the physical side length and the diffusion length. -/

noncomputable section
open Real MeasureTheory Set
open UV.SectorPlane
open UV.ExtendCurvaturePotential (torusCharacter torusCharacter_point_norm)
open scoped ENNReal
namespace UV.RadialSinglet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def lockedTorusDiagonal (diamond : Plane E) (X₀ : ℝ) (x : Spatial) (c t : ℝ) : ℝ :=
  ∑' k : Fin 4 → ℤ, exp (-(c*t) * ∑ i, (k i : ℝ)^2) *
    ‖torusCharacter k (diamond.wilsonTorus (diamond.embedGTL X₀ x).1 x)‖ ^ 2

/-- The squared Fourier readout at one locked point cancels its affine
offset phase, including in the zero GT mode. -/
theorem lockedTorusDiagonal_eq (diamond : Plane E) (X₀ : ℝ) (x : Spatial) (c t : ℝ) :
    lockedTorusDiagonal diamond X₀ x c t = torusTrace c t := by
  simp only [lockedTorusDiagonal,torusCharacter_point_norm,one_pow,mul_one,torusTrace]

private theorem normal_trace_all_times {H : ℝ → ℝ} {c d : ℝ} {p : ℕ}
    (hc : 0 < c) (hd : 0 < d) (h : HeatOrder H p 1)
    (hLate : ∃ M : ℝ, ∀ t ∈ Ici 1, H t ≤ M) :
    fullGammaTraceMass (fun t => torusTrace c t * H t) d < ⊤ ↔ ((2+p : ℕ) : ℝ) < d := by
  apply fullGammaTraceMass_lt_top_iff (torus_normal_heat_order hc h) (shortTime_pos hc) hd
  obtain ⟨M,hM⟩ := hLate
  obtain ⟨_,b,_,hb,hH⟩ := h
  let T := shortTime c
  have hT : 0 < T := shortTime_pos hc
  let B := max M (b/T^p)
  have hB : 0 ≤ B := (div_pos hb (pow_pos hT _)).le.trans (le_max_right _ _)
  refine ⟨torusTrace c T * B,?_⟩
  intro t ht
  have ht' : 0 < t := hT.trans_le ht
  have hHt : H t ≤ B := by
    rcases le_total t 1 with hsmall|hlarge
    · exact ((hH t ⟨ht',hsmall⟩).2.trans (div_le_div_of_nonneg_left hb.le (pow_pos hT _) (pow_le_pow_left₀ hT.le ht p))).trans (le_max_right _ _)
    · exact (hM t hlarge).trans (le_max_left _ _)
  have hn : 0 ≤ torusTrace c t := tsum_nonneg (fun _ => (exp_pos _).le)
  exact (mul_le_mul_of_nonneg_left hHt hn).trans
    (mul_le_mul_of_nonneg_right (torusTrace_antitone hc hT ht' ht) hB)

/-- Both directions for the complete positive proper-time integrals at a
locked point. Beyond unit heat time it suffices to bound each normal trace. -/
theorem locked_full_thresholds (diamond : Plane E) (X₀ : ℝ) (x : Spatial)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {Krad Kall : ℝ → ℝ → ℝ}
    (hr : DiagonalBounds Krad radialProfile)
    (ha : DiagonalBounds Kall (fun t _ => (t ^ 124)⁻¹))
    (hR : ∃ M : ℝ, ∀ t ∈ Ici 1, radialTrace Krad t ≤ M)
    (hA : ∃ M : ℝ, ∀ t ∈ Ici 1, radialTrace Kall t ≤ M) :
    (fullGammaTraceMass (fun t => lockedTorusDiagonal diamond X₀ x c t * radialTrace Krad t) d < ⊤ ↔ 4 < d) ∧
    (fullGammaTraceMass (fun t => lockedTorusDiagonal diamond X₀ x c t * radialTrace Kall t) d < ⊤ ↔ 126 < d) := by
  simp only [lockedTorusDiagonal_eq]
  exact ⟨by simpa using normal_trace_all_times hc hd (singlet_heat_order hr) hR,
    by simpa using normal_trace_all_times hc hd (full_angular_heat_order ha) hA⟩

end UV.RadialSinglet
