import UV.ContinueRoughCurvatureAngular
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Interval.Set.Infinite

/-! The angular assumptions alone do not ensure Lebesgue measurability in the radius. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal lp

namespace UV.RoughCurvature

/-- A Lebesgue nonmeasurable set of radii, including after completion and restriction
to the open collar. Choose one representative per rational-translation class. -/
theorem exists_nonmeasurable_collar_radii :
    ∃ V ⊆ Ioo (0 : ℝ) 1, ¬ NullMeasurableSet V (volume.restrict (Ioo 0 1)) := by
  classical
  let R : Setoid (Ioo (0 : ℝ) 1) :=
    { r := fun x y => ∃ q : ℚ, (x : ℝ) + q = y
      iseqv := ⟨fun x => ⟨0, by simp⟩, by
        rintro x y ⟨q, h⟩
        exact ⟨-q, by push_cast; linarith⟩, by
        rintro x y z ⟨q, hq⟩ ⟨p, hp⟩
        exact ⟨q+p, by push_cast; linarith⟩⟩ }
  let V := range (fun c : Quotient R => (c.out : ℝ))
  have hsub : V ⊆ Ioo (0 : ℝ) 1 := by rintro _ ⟨c, rfl⟩; exact c.out.property
  refine ⟨V, hsub, fun hm => ?_⟩
  have hV := (nullMeasurableSet_restrict_of_subset hsub).mp hm
  let T (q : ℚ) := (fun x : ℝ => x + q) ⁻¹' V
  have hmass (q : ℚ) : volume (T q) = volume V := measure_preimage_add_right _ _ _
  have hcover : Ioo (0 : ℝ) 1 ⊆ ⋃ q : ℚ, T q := by
    intro x hx
    let y : Ioo (0 : ℝ) 1 := ⟨x,hx⟩
    let c := Quotient.mk R y
    obtain ⟨q,hq⟩ : R.r y c.out := Quotient.exact c.out_eq.symm
    exact mem_iUnion.mpr ⟨q, ⟨c, hq.symm⟩⟩
  have hpos : volume V ≠ 0 := by
    intro h
    have hu := measure_iUnion_null (fun q => (hmass q).trans h)
    have hl := (measure_mono hcover).trans_eq hu
    norm_num [Real.volume_Ioo] at hl
  let I := Ioo (0 : ℚ) 1
  letI : Infinite I := Ioo.infinite (by norm_num)
  have hd : Pairwise (fun i j : I => Disjoint (T i) (T j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨a, ha⟩ ⟨b, hb⟩
    have hrel : R.r a.out b.out := by
      refine ⟨(j : ℚ) - i, ?_⟩
      push_cast
      linarith
    have he := Quotient.sound hrel
    rw [a.out_eq, b.out_eq] at he
    subst b
    apply hij
    apply Subtype.ext
    exact_mod_cast (show ((i : ℚ) : ℝ) = (j : ℚ) by linarith)
  have hb : (⋃ q : I, T q) ⊆ Ioo (-1 : ℝ) 1 := by
    intro x hx
    obtain ⟨q,hq⟩ := mem_iUnion.mp hx
    obtain ⟨hl, hu⟩ := hsub hq
    have h₁ : (0 : ℝ) < (q : ℚ) := by exact_mod_cast q.property.1
    have h₂ : ((q : ℚ) : ℝ) < 1 := by exact_mod_cast q.property.2
    change 0 < x + (q : ℚ) at hl
    change x + (q : ℚ) < 1 at hu
    exact ⟨by linarith, by linarith⟩
  have hi := measure_iUnion₀ (μ := volume) (f := fun q : I => T q)
    (fun i j h => (hd h).aedisjoint)
    (fun q => hV.preimage (measurePreserving_add_right volume ((q : ℚ) : ℝ)).quasiMeasurePreserving)
  have hbound := measure_mono (μ := volume) hb
  simp_rw [hi, hmass, ENNReal.tsum_const_eq_top_of_ne_zero hpos, Real.volume_Ioo] at hbound
  exact ENNReal.ofReal_ne_top (top_unique hbound)

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The pair of opposite harmonics is the real trigonometric polynomial
twice the cosine of the indicated frequency. -/
def pairedAngularHarmonic (k : ℤ) : AngularProfile :=
  fourierBasis k + fourierBasis (-k)

private theorem pairedAngularHarmonic_coeff (k j : ℤ) :
    fourierCoeff (pairedAngularHarmonic k) j =
      (if j = k then 1 else 0) + (if j = -k then 1 else 0) := by
  rw [← fourierBasis_repr]
  simp only [pairedAngularHarmonic, map_add, HilbertBasis.repr_self, lp.coeFn_add, Pi.add_apply]
  have coordinate (a : ℤ) :
      (lp.single 2 a (1 : ℂ) : ℓ²(ℤ, ℂ)) j = (if j = a then 1 else 0) := by
    split_ifs with h
    · subst a
      exact lp.single_apply_self _ _ _
    · exact lp.single_apply_ne _ _ _ h
  rw [coordinate, coordinate]

private theorem pairedAngularHarmonic_norm_sq {k : ℤ} (hk : k ≠ 0) :
    ‖pairedAngularHarmonic k‖ ^ 2 = 2 := by
  let b : HilbertBasis ℤ ℂ AngularProfile := fourierBasis
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
    (b k) (b (-k)) (b.orthonormal.2 (show k ≠ -k by omega))
  change ‖b k + b (-k)‖ ^ 2 = _
  rw [pow_two, h, b.orthonormal.norm_eq_one, b.orthonormal.norm_eq_one]
  norm_num

/-- The positive-frequency absolute readout can fail to be measurable even
when every radius has a bounded, real trigonometric polynomial of zero mean. -/
theorem angular_bounds_do_not_imply_radial_measurability :
    ∃ b : ℝ → AngularProfile,
      (∀ r, b r = pairedAngularHarmonic 1 ∨ b r = pairedAngularHarmonic 2) ∧
      (∀ r, fourierCoeff (b r) 0 = 0 ∧ ‖b r‖ ^ 2 = 2) ∧
      ¬ AEMeasurable (fun r => ‖fourierCoeff (b r) 1‖) (volume.restrict (Ioo 0 1)) := by
  classical
  obtain ⟨V, _, hV⟩ := exists_nonmeasurable_collar_radii
  let b (r : ℝ) := if r ∈ V then pairedAngularHarmonic 1 else pairedAngularHarmonic 2
  refine ⟨b, fun r => ?_, fun r => ?_, fun h => ?_⟩
  · by_cases hr : r ∈ V <;> simp [b,hr]
  · by_cases hr : r ∈ V
    · simpa [b,hr,pairedAngularHarmonic_coeff] using pairedAngularHarmonic_norm_sq (k := 1) (by decide)
    · simpa [b,hr,pairedAngularHarmonic_coeff] using pairedAngularHarmonic_norm_sq (k := 2) (by decide)
  · apply hV
    have he : (fun r => ‖fourierCoeff (b r) 1‖) ⁻¹' {(1 : ℝ)} = V := by
      ext r
      by_cases hr : r ∈ V <;> simp [b, hr, pairedAngularHarmonic_coeff]
    rw [← he]
    exact h.nullMeasurableSet_preimage (measurableSet_singleton _)

end UV.RoughCurvature
