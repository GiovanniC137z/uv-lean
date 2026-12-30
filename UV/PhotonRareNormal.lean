import UV.PhotonRareBlock
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Chebyshev

/-! The actual whitened block is the product of d independent standard real
coordinates in an orthonormal frame. Only the one-coordinate laws are needed
to show finiteness and strict positivity of the rare-event normalization. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal RealInnerProductSpace
namespace UV.PhotonRare

abbrev Block (d : ℕ) := EuclideanSpace ℝ (Fin d)

def white (d : ℕ) : Measure (Block d) :=
  Measure.map (WithLp.toLp 2) (Measure.pi (fun _ : Fin d => gaussianReal 0 1))

variable {d : ℕ} {R c : ℝ}

instance (d : ℕ) : IsProbabilityMeasure (white d) := by
  unfold white
  exact Measure.isProbabilityMeasure_map (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable.aemeasurable

theorem coordinate (i : Fin d) :
    MeasurePreserving (fun y : Block d => y i) (white d) (gaussianReal 0 1) := by
  have hm : Measurable (fun y : Block d => y i) := by fun_prop
  refine ⟨hm,?_⟩
  rw [white,Measure.map_map hm (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable]
  exact (measurePreserving_eval (μ:=fun _ : Fin d => gaussianReal 0 1) i).map_eq

theorem gaussian_tail (x : ℝ) : 0 < gaussianReal 0 1 (Ioi x) := by
  rw [gaussianReal_apply_eq_integral _ one_ne_zero,ENNReal.ofReal_pos]
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ (gaussianPDFReal_nonneg _ _)) (integrable_gaussianPDFReal _ _).integrableOn).mpr ?_
  refine lt_of_lt_of_le (isOpen_Ioi.measure_pos volume (nonempty_Ioi : (Ioi x).Nonempty)) (measure_mono ?_)
  intro z hz
  exact ⟨(gaussianPDFReal_pos _ _ _ one_ne_zero).ne',hz⟩

theorem block_fourth (d : ℕ) : Integrable (fun y : Block d => ‖y‖^4) (white d) := by
  have hi (i : Fin d) : Integrable (fun y : Block d => ‖y i‖^4) (white d) := by
    have hi : MemLp (fun y : Block d => y i) 4 (white d) :=
      (memLp_id_gaussianReal' _ (by finiteness)).comp_measurePreserving (coordinate i)
    exact hi.integrable_norm_pow (by norm_num)
  have h := (integrable_finset_sum Finset.univ (fun i _ => hi i)).const_mul (d:ℝ)
  refine h.mono' (by fun_prop) ?_
  filter_upwards with y
  rw [norm_of_nonneg (by positivity),show ‖y‖^4=(‖y‖^2)^2 by ring,EuclideanSpace.norm_sq_eq]
  have he := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i : Fin d => ‖y i‖^2)
  simpa only [Finset.card_univ,Fintype.card_fin,←pow_mul,Nat.reduceMul] using he

theorem normalization (hd : 2≤d) (hR : (d:ℝ)+3<R) :
    Integrable (tail (d:ℝ) R) (white d) ∧
    0 < ∫ y,tail (d:ℝ) R y ∂white d := by
  have hm : Measurable (tail (d:ℝ) R : Block d → ℝ) := by
    unfold tail
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_id'.norm.pow_const 2))
      (by fun_prop) measurable_const
  have hp : 0 ≤ (tail (d:ℝ) R : Block d → ℝ) := by
    intro y
    unfold tail
    split
    · exact mul_nonneg (by linarith) (sq_nonneg _)
    · exact le_rfl
  have hi : Integrable (tail (d:ℝ) R) (white d) := by
    refine (block_fourth d).mono' hm.aestronglyMeasurable ?_
    filter_upwards with y
    rw [norm_of_nonneg (hp y)]
    unfold tail
    split
    · nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (sq_nonneg ‖y‖)]
    · positivity
  refine ⟨hi,(integral_pos_iff_support_of_nonneg hp hi).mpr ?_⟩
  let i : Fin d := ⟨0,by omega⟩
  have h := gaussian_tail (√R)
  rw [← (coordinate i).measure_preimage measurableSet_Ioi.nullMeasurableSet] at h
  refine lt_of_lt_of_le h (measure_mono ?_)
  intro y hy
  change √R < y i at hy
  have hl : y i ≤ ‖y‖ := (le_abs_self _).trans ((norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le y i))
  have hr : R<‖y‖^2 := (sqrt_lt' (by linarith [sqrt_nonneg R] : 0<‖y‖)).mp (hy.trans_le hl)
  rw [Function.mem_support,tail,if_pos hr]
  exact (mul_pos (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) d])).ne'

end UV.PhotonRare
