import UV.HeatLinkMaxwellCovariance

/-! The two real quadratures are a single conjugate pair. Their
change of coordinates preserves the transverse covariance. -/

noncomputable section
open Filter Real UV.NextCurvatureLaw UV.SectorPlane UV.ContinueCurvatureModes
open UV.ExtendCurvaturePotential UV.ResumeCurvatureSmooth UV.RevisionCurvatureDeterminant
namespace UV.HeatLinkMaxwell

open private negativeMode firstActive_neg firstActive_nonzero mode_not_eq_negative
  from UV.ContinueCurvatureModes

def reflectMode (k : MeanZeroMode) : MeanZeroMode := ⟨-k.1,neg_ne_zero.mpr k.2⟩

theorem reflect_twice (k : MeanZeroMode) : reflectMode (reflectMode k) = k := by
  ext i
  simp [reflectMode]

def symmetricModes (S : Finset MeanZeroMode) := S ∪ S.image reflectMode

theorem symmetric_cofinal : Tendsto symmetricModes atTop atTop :=
  tendsto_atTop_mono (fun _ => Finset.subset_union_left) tendsto_id

theorem symmetric_mem {S : Finset MeanZeroMode} {k : MeanZeroMode}
    (h : k ∈ symmetricModes S) : reflectMode k ∈ symmetricModes S := by
  rcases Finset.mem_union.mp h with hk|hk
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk)
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    rw [reflect_twice]
    exact Finset.mem_union_left _ hj

def quadrature (k : MeanZeroMode) (b : Bool) : ℂ :=
  (Real.sqrt 2:ℂ) / 2 * (if 0 < k.1 (firstActive k) then 1
    else if b then Complex.I else -Complex.I)

theorem reflect_distinct (k : MeanZeroMode) : reflectMode k ≠ k :=
  fun h => mode_not_eq_negative k (congrArg Subtype.val h)

theorem reflect_inj {k l : MeanZeroMode} : reflectMode k = reflectMode l ↔ k = l :=
  (Function.LeftInverse.injective (f:=reflectMode) (g:=reflectMode) reflect_twice).eq_iff

theorem reflect_point (k : MeanZeroMode) : phaseVector (reflectMode k) = -phaseVector k := by
  ext i
  simp [phaseVector,reflectMode]

theorem reflect_length (k : MeanZeroMode) :
    latticeFrequency (reflectMode k) = latticeFrequency k := by
  simp [reflectMode,latticeFrequency]

theorem quadrature_norm (k : MeanZeroMode) :
    quadrature k true * quadrature k false = 1/2 := by
  have hs : ((Real.sqrt 2:ℝ):ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold quadrature
  by_cases h : 0 < k.1 (firstActive k) <;> simp [h] <;> ring_nf <;> rw [hs]
  all_goals norm_num [Complex.I_sq]

theorem quadrature_cancel (k : MeanZeroMode) :
    quadrature k true ^ 2 + quadrature (reflectMode k) false ^ 2 = 0 ∧
    quadrature k false * quadrature (reflectMode k) false +
      quadrature k true * quadrature (reflectMode k) true = 0 := by
  have he : firstActive (reflectMode k) = firstActive k := firstActive_neg k
  have hn : (reflectMode k).val (firstActive k) = -k.val (firstActive k) := rfl
  rcases lt_or_gt_of_ne (firstActive_nonzero k) with h|h
  · have hp : 0 < -k.val (firstActive k) := by omega
    simp [quadrature,he,hn,h.not_gt,hp,mul_pow,Complex.I_sq] <;> ring
  · have hp : ¬ 0 < -k.val (firstActive k) := by omega
    simp [quadrature,he,hn,h,hp,mul_pow,Complex.I_sq] <;> ring

def signal (k : MeanZeroMode) (u : UnitVector OSFourSpace) (X : Sample) : ℂ :=
  quadrature k true * (rawCoefficient k u X:ℂ) +
    quadrature (reflectMode k) false * (rawCoefficient (reflectMode k) u X:ℂ)

theorem raw_signal (k : MeanZeroMode) (u : UnitVector OSFourSpace) (X : Sample) :
    (rawCoefficient k u X:ℂ) =
      quadrature k false * signal k u X +
      quadrature k true * signal (reflectMode k) u X := by
  unfold signal
  rw [reflect_twice]
  linear_combination
    -2 * (rawCoefficient k u X:ℂ) * quadrature_norm k -
      (rawCoefficient (reflectMode k) u X:ℂ) * (quadrature_cancel k).2

end UV.HeatLinkMaxwell