import UV.ContinueOrderedHopPlacementDegree

/-! Sharp fixed-order costs of each explicit hard or interpolated source endpoint term. -/

noncomputable section
open MeasureTheory Finset Set
open scoped RealInnerProductSpace

namespace UV.SectorPlane.OrderedTwoBandPath
open HoppingPlacement

theorem ordinary_grade {N : ℕ} (j : Fin N) (m : ElectricMark) : (ordinaryTerm j m).grade = 1 := by
  rcases m with ⟨ν,p,_|e⟩ <;> simp [ordinaryTerm,grade_combine,grade_scale,grade_slot,grade_prefix,HoppingSlotInsertion.grade]

theorem difference_grade {N : ℕ} (j : Fin N) (i : Fin (j.val+1)) (t : Bool)
    (s θ η μ ν : ℝ) (p : Spatial) (v : UnitVector Spatial) : (differenceTerm j i t s θ η μ ν p v).grade = 1 := by
  cases t <;> simp [differenceTerm,interpolatedDerivative,interpolatedPhases,grade_combine,grade_scale,
    grade_slot,grade_prefix,HoppingSlotInsertion.grade]

theorem soft_scalar_grade {N : ℕ} (j : Fin N) (i : Fin (j.val+1)) (t : Bool) (ν : ℝ) (p : Spatial) (θ : ℝ) :
    (softScalarTerm j i t ν p θ).grade = 2 := by
  simp [softScalarTerm,difference_grade,grade_combine,scalarPulseTerm,grade_prefix,grade_slot,HoppingSlotInsertion.grade]

theorem soft_transverse_grade {N : ℕ} (j : Fin N) (i : Fin (j.val+1)) (t : Bool) (ν : ℝ) (p : Spatial)
    (e : UnitVector Spatial) (s θ : ℝ) : (softTransverseTerm j i t ν p e s θ).grade = 2 := by
  simp [softTransverseTerm,difference_grade,grade_combine,zeroLinkTerm,grade_scale,grade_slot,HoppingSlotInsertion.grade]

private theorem difference_coefficient {N : ℕ} (j : Fin N) (i : Fin (j.val+1)) (t : Bool)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (θ η μ ν : ℝ) (p : Spatial) (v : UnitVector Spatial)
    (hη : |η| ≤ 1) (hμ : |μ| ≤ 1) : ‖(differenceTerm j i t s θ η μ ν p v).coefficient‖ ≤ 1 := by
  have hw : |segmentWeight s i| ≤ 1 := by
    unfold segmentWeight; split <;> simp [abs_of_nonneg hs.1,hs.2]
  cases t
  · simp only [differenceTerm,interpolatedDerivative,interpolatedPhases,combine,alongPrefix,scale,atSlot,
      Bool.false_eq_true,if_false,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_one₀ hμ (abs_nonneg _) hw
  · simpa only [differenceTerm,interpolatedDerivative,interpolatedPhases,combine,alongPrefix,scale,atSlot,
      if_true,mul_one,Complex.norm_real,Real.norm_eq_abs] using hη

theorem ordinary_coefficient {N : ℕ} (j : Fin N) (m : ElectricMark) : ‖(ordinaryTerm j m).coefficient‖=1 := by
  rcases m with ⟨ν,p,_|e⟩ <;> simp [ordinaryTerm,combine,scale,atSlot,alongPrefix]

theorem soft_scalar_coefficient {N : ℕ} (j : Fin N) (i : Fin (j.val+1)) (t : Bool) (ν : ℝ)
    (p : Spatial) (θ : ℝ) : ‖(softScalarTerm j i t ν p θ).coefficient‖ ≤ 1 := by
  simpa only [softScalarTerm,scalarPulseTerm,combine,atSlot,alongPrefix,mul_one] using
    difference_coefficient j i t (s := 0) (by simp) θ 0 1 0 p (orderedHopSoftDirection p) (by simp) (by simp)

theorem soft_transverse_coefficient {N : ℕ} (j : Fin N) (i : Fin (j.val+1)) (t : Bool) (ν : ℝ)
    (p : Spatial) (e : UnitVector Spatial) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (θ : ℝ) :
    ‖(softTransverseTerm j i t ν p e s θ).coefficient‖ ≤ 1 := by
  obtain ⟨_,_,ht,hp⟩ := orderedHop_transverse_soft_coordinates ν p
  simpa only [softTransverseTerm,zeroLinkTerm,combine,atSlot,scale,mul_one,norm_mul,norm_neg,
    Complex.norm_I,mul_one] using difference_coefficient j i t hs θ _ _ ν p (orderedHopSoftDirection p) ht hp

end UV.SectorPlane.OrderedTwoBandPath
