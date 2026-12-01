import UV.RelativeChordTrace
import UV.ContinueNormalPhotonEnvelope
import UV.ContinueNormalLatticeLoops

/-! The massive proper-time majorant, including its nonzero lattice
images near the origin on a fixed four-torus. -/
noncomputable section
namespace UV.RelativeSoft
open MeasureTheory Set Real

def massiveLiftDensity (m ρ t : ℝ) :=
  (m*(t⁻¹)^2+ρ*(t⁻¹)^3)*exp (-(ρ^2/4)*t⁻¹-m^2*t)

def massiveLiftCost (m ρ : ℝ) := ∫ t in Ioi 0, massiveLiftDensity m ρ t

/-- Keeping part of the mass in the heat exponent gives exponential
off-diagonal decay as well as the short-distance inverse powers. -/
theorem relative_chord_massive_decay {m ρ : ℝ} (hm : 0 < m) (hρ : 0 < ρ) :
    0 ≤ massiveLiftCost m ρ ∧
      massiveLiftCost m ρ ≤ exp (-m*ρ/2)*(16*m/ρ^2+256/ρ^3) := by
  obtain ⟨hi,_⟩ := relative_chord_free_lift hm hρ
  obtain ⟨hj,hb⟩ := relative_chord_free_lift (half_pos hm) (half_pos hρ)
  have hc : 0 ≤ 2*exp (-m*ρ/2) := by positivity
  have pt (t : ℝ) (ht : 0<t) : massiveLiftDensity m ρ t ≤
      (2*exp (-m*ρ/2))*massiveLiftDensity (m/2) (ρ/2) t := by
    have he : -(ρ^2/4)*t⁻¹-m^2*t ≤ -m*ρ/2 + (-((ρ/2)^2/4)*t⁻¹-(m/2)^2*t) := by
      apply le_of_mul_le_mul_right (a := t) _ ht
      field_simp
      nlinarith [sq_nonneg (ρ-2*m*t),sq_nonneg ρ,sq_nonneg (m*t)]
    unfold massiveLiftDensity
    apply (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he)
      (show 0 ≤ m*(t⁻¹)^2+ρ*(t⁻¹)^3 by positivity)).trans_eq
    rw [exp_add]; ring
  constructor
  · apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := ht
    dsimp [massiveLiftDensity]; positivity
  · unfold massiveLiftCost
    have h := setIntegral_mono_on hi (hj.const_mul (2*exp (-m*ρ/2))) measurableSet_Ioi pt
    rw [integral_const_mul] at h
    apply h.trans ((mul_le_mul_of_nonneg_left hb hc).trans_eq ?_)
    field_simp
    ring

/-- In a neighborhood of the zero image, all remaining images of the
massive proper-time majorant have a common summable lattice majorant. -/
theorem relative_chord_regular_images (b : NormalReciprocalBasis) {m : ℝ} (hm : 0<m) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M : NormalReciprocalLattice b → ℝ, Summable M ∧
      ∀ (x : OSFourSpace), (‖x‖ ≤ δ ∨ ∀ w : NormalReciprocalLattice b, ‖x‖ ≤ ‖(w:OSFourSpace)+x‖) → ∀ k : NormalReciprocalLattice b, k ≠ 0 →
        ‖massiveLiftCost m ‖(k:OSFourSpace)+x‖‖ ≤ M k := by
  obtain ⟨d,hd,gap⟩ := normal_lattice_mode_gap b
  let δ := d/2
  have hδ : 0<δ := half_pos hd
  let C := 16*m/δ^2+256/δ^3
  let g := fun z : OSFourSpace => exp (-(m/4)*‖z‖)
  obtain ⟨_,_,H⟩ := normal_lattice_exponential_shifts b (show 0<m/4 by positivity)
  have hi : Integrable g (normalLatticeMeasure b) := by simpa [g] using (H 0).1
  have mg : Measurable g := by dsimp [g]; fun_prop
  have hj := (integrable_map_measure mg.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mp hi
  have sm : Summable (fun k : NormalReciprocalLattice b => g k) := (integrable_count_iff.mp hj).congr
    (fun k => Real.norm_of_nonneg (exp_pos _).le)
  refine ⟨δ,hδ,fun k => C*g k,sm.mul_left C,?_⟩
  intro x hx k hk
  let ρ := ‖(k:OSFourSpace)+x‖
  have htri : ‖(k:OSFourSpace)‖ ≤ ρ+‖x‖ := by
    simpa [ρ] using norm_sub_le ((k:OSFourSpace)+x) x
  have hgap := gap k hk
  have hhalf : ‖(k:OSFourSpace)‖/2 ≤ ρ := by
    rcases hx with near | nearest
    · dsimp [δ] at near; linarith
    · linarith [show ‖x‖ ≤ ρ from nearest k]
  have hlow : δ ≤ ρ := by dsimp [δ]; linarith
  obtain ⟨h0,hb⟩ := relative_chord_massive_decay hm (hδ.trans_le hlow)
  rw [Real.norm_of_nonneg h0]
  apply hb.trans
  change _ ≤ C*g k
  rw [mul_comm C]
  apply mul_le_mul _ _ (by positivity) (exp_pos _).le
  · apply exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hhalf hm.le]
  · dsimp only [C]
    gcongr

end UV.RelativeSoft
