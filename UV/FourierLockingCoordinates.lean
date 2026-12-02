import Mathlib.Analysis.Distribution.FourierSchwartz
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Prod

/-! Concrete coordinates for the full Fourier-locking distribution.  The
first coordinate of the shear is the sum of all ambient momenta.  Its
other coordinates remain independent, including the empty tail in K=1. -/

noncomputable section
open MeasureTheory
open scoped SchwartzMap FourierTransform

namespace UV

abbrev LockingSpace (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
abbrev LockingTail (n : ℕ) := Fin n → ℝ

def lockingShearLinearEquiv (n : ℕ) :
    (ℝ × LockingTail n) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun p := Fin.cons (p.1 - ∑ i, p.2 i) p.2
  invFun v := (∑ i, v i, fun i => v i.succ)
  left_inv p := by
    apply Prod.ext
    · simp [Fin.sum_univ_succ]
    · rfl
  right_inv v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Fin.sum_univ_succ]
    · rfl
  map_add' p q := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Finset.sum_add_distrib]
      ring
    · rfl
  map_smul' a p := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Finset.mul_sum, mul_sub]
    · rfl

def lockingShear (n : ℕ) : (ℝ × LockingTail n) ≃L[ℝ] LockingSpace n :=
  (lockingShearLinearEquiv n).toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)).symm

@[simp] theorem lockingShear_apply (n : ℕ) (p : ℝ × LockingTail n) :
    lockingShear n p = WithLp.toLp 2 (Fin.cons (p.1 - ∑ i, p.2 i) p.2) := rfl

def lockingDiagonal (n : ℕ) : ℝ →L[ℝ] LockingSpace n :=
  (({ toFun := fun t => WithLp.toLp 2 (fun _ : Fin (n + 1) => t)
      map_add' := by intro a b; rfl
      map_smul' := by intro a b; rfl } : ℝ →ₗ[ℝ] LockingSpace n)).toContinuousLinearMap

@[simp] theorem lockingDiagonal_apply (n : ℕ) (t : ℝ) (i : Fin (n + 1)) :
    lockingDiagonal n t i = t := rfl

theorem lockingDiagonal_antilipschitz (n : ℕ) :
    AntilipschitzWith 1 (lockingDiagonal n) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro s t
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  exact PiLp.norm_apply_le (lockingDiagonal n s - lockingDiagonal n t) 0

theorem lockingDiagonal_inner (n : ℕ) (v : LockingSpace n) (t : ℝ) :
    inner ℝ v (lockingDiagonal n t) = (∑ i, v i) * t := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum, mul_comm]

theorem lockingShear_sum (n : ℕ) (p : ℝ × LockingTail n) :
    (∑ i, lockingShear n p i) = p.1 := by
  simp [Fin.sum_univ_succ]

def lockingCoordinateMeasurableEquiv (n : ℕ) :
    (ℝ × LockingTail n) ≃ᵐ LockingSpace n :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm.trans
    (EuclideanSpace.measurableEquiv (Fin (n + 1))).symm

@[simp] theorem lockingCoordinateMeasurableEquiv_apply (n : ℕ)
    (p : ℝ × LockingTail n) :
    lockingCoordinateMeasurableEquiv n p = WithLp.toLp 2 (Fin.cons p.1 p.2) := by
  simp only [lockingCoordinateMeasurableEquiv, MeasurableEquiv.trans_apply,
    MeasurableEquiv.piFinSuccAbove_symm_apply, EuclideanSpace.coe_measurableEquiv_symm,
    Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_zero, cast_eq]

theorem lockingCoordinateMeasurePreserving (n : ℕ) :
    MeasurePreserving (lockingCoordinateMeasurableEquiv n) :=
  (EuclideanSpace.volume_preserving_measurableEquiv (Fin (n + 1))).symm.comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm

theorem locking_full_integral (n : ℕ) (g : LockingSpace n → ℂ)
    (hg : Integrable g) :
    (∫ v, g v) = ∫ x : ℝ, ∫ y : LockingTail n, g (WithLp.toLp 2 (Fin.cons x y)) := by
  rw [← (lockingCoordinateMeasurePreserving n).integral_comp']
  simpa only [Measure.volume_eq_prod, Function.comp_apply, lockingCoordinateMeasurableEquiv_apply] using
    integral_prod _ ((lockingCoordinateMeasurePreserving n).integrable_comp_of_integrable hg)

theorem lockingShearMeasurePreserving (n : ℕ) : MeasurePreserving (lockingShear n) := by
  have hs : MeasurePreserving (fun p : LockingTail n × ℝ => (p.1,p.2 - ∑ i, p.1 i))
      (volume.prod volume) (volume.prod volume) := by
    exact (MeasurePreserving.id (volume : Measure (LockingTail n))).skew_product
      (by fun_prop) (Filter.Eventually.of_forall fun y =>
        (measurePreserving_sub_right volume (∑ i, y i)).map_eq)
  have ht : MeasurePreserving (fun p : ℝ × LockingTail n => (p.1 - ∑ i, p.2 i,p.2)) := by
    simpa only [Function.comp_apply, Prod.swap_prod_mk, Measure.volume_eq_prod] using
      Measure.measurePreserving_swap.comp (hs.comp Measure.measurePreserving_swap)
  have he : (lockingShear n : (ℝ × LockingTail n) → LockingSpace n) =
      (lockingCoordinateMeasurableEquiv n) ∘
        (fun p : ℝ × LockingTail n => (p.1 - ∑ i, p.2 i,p.2)) := by
    funext p
    simp only [Function.comp_apply, lockingShear_apply, lockingCoordinateMeasurableEquiv_apply]
  rw [he]
  exact (lockingCoordinateMeasurePreserving n).comp ht

theorem locking_fourier_restriction_integrable (n : ℕ) (φ : 𝓢(LockingSpace n, ℂ)) :
    Integrable (fun t : ℝ => Real.fourierIntegral φ (lockingDiagonal n t)) := by
  exact (SchwartzMap.compCLMOfAntilipschitz ℂ
    (lockingDiagonal n).hasTemperateGrowth (lockingDiagonal_antilipschitz n)
    (SchwartzMap.fourierTransformCLM ℂ φ)).integrable

end UV
