import UV.NextOpticalOverlap
import UV.ContinuationSectorPlane
import Mathlib.Analysis.InnerProductSpace.l2Space

noncomputable section
open MeasureTheory Filter UV.SectorPlane UV.ContinuationBoostSpectrum
open scoped Topology ENNReal
namespace UV.MassTower

/-- A scalar overlap controls the error even for an infinite Hilbert
sum of columns. No uniform truncation of the level labels is needed. -/
theorem displacement_limit {E : Type*} [NormedAddCommGroup E] (F : Spatial → E)
    (hi : Integrable (fun k => ‖F k‖^2))
    (meas : ∀ p, AEStronglyMeasurable (fun k => ‖F (k+p)-F k‖^2) volume)
    {α : Type*} {l : Filter α} (p : α → Spatial) (hp : Tendsto (fun z => ‖p z‖) l atTop) :
    Tendsto (fun z => ∫ k, ‖F (k+p z)-F k‖^2) l (𝓝 (2*∫ k, ‖F k‖^2)) := by
  let A := fun k => Matrix.of (fun _ _ : Fin 1 => (‖F k‖ : ℂ))
  have iA : Integrable (fun k => chargeInclusiveSquare (A k)) := by
    simpa [A,chargeInclusiveSquare,Complex.normSq_ofReal,pow_two] using hi
  have decay : Tendsto (fun z => ∫ k, ‖F (k+p z)‖ * ‖F k‖) l (𝓝 0) := by
    simpa [A,matrixOverlap] using matrixOverlap_tendsto_zero iA p hp
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [decay.eventually (gt_mem_nhds (half_pos he))] with z hz
  have it : Integrable (fun k => ‖F (k+p z)‖^2) :=
    (measurePreserving_add_right volume (p z)).integrable_comp_of_integrable hi
  have im : Integrable (fun k => ‖F (k+p z)‖ * ‖F k‖) := by
    refine (it.add hi).mono' ?_ (ae_of_all _ fun k => ?_)
    · have a := it.aestronglyMeasurable
      have b := hi.aestronglyMeasurable
      simpa [Real.sqrt_sq] using
        (a.aemeasurable.sqrt.mul b.aemeasurable.sqrt).aestronglyMeasurable
    · simp only [Pi.add_apply,Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      nlinarith [sq_nonneg (‖F (k+p z)‖-‖F k‖)]
  have id : Integrable (fun k => ‖F (k+p z)-F k‖^2) := by
    refine ((it.add hi).add (im.const_mul 2)).mono' (meas _) (ae_of_all _ fun k => ?_)
    simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (F (k+p z)) (F k)) 2]
  rw [Real.dist_eq]
  have tr : (∫ k, ‖F (k+p z)‖^2) = ∫ k, ‖F k‖^2 :=
    integral_add_right_eq_self (fun k => ‖F k‖^2) (p z)
  rw [two_mul]
  have avg : (∫ k, ‖F k‖^2) + (∫ k, ‖F k‖^2) =
      ∫ k, ‖F (k+p z)‖^2 + ‖F k‖^2 := by rw [integral_add it hi,tr]
  have isum : Integrable (fun k => ‖F (k+p z)‖^2 + ‖F k‖^2) := it.add hi
  rw [avg,←integral_sub id isum]
  apply lt_of_le_of_lt abs_integral_le_integral_abs
  apply lt_of_le_of_lt _ (show (∫ k, 2*(‖F (k+p z)‖*‖F k‖)) < ε by
    rw [integral_const_mul]; linarith)
  apply integral_mono (id.sub (it.add hi)).abs (im.const_mul 2)
  intro k
  simp only [Pi.sub_apply,Pi.add_apply]
  apply abs_le.mpr
  constructor
  · nlinarith [pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le (F (k+p z)) (F k)) 2,
      sq_abs (‖F (k+p z)‖ - ‖F k‖)]
  · nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (F (k+p z)) (F k)) 2]

variable {H ι : Type*} [NormedAddCommGroup H]

/-- Scalar Parseval sum for the countably many occupied columns. -/
theorem column_square (u : lp (fun _ : ι => H) 2) :
    (∑' i, ‖u i‖^2) = ‖u‖^2 := by
  have h := (lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) u).tsum_eq
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using h

/-- Apply the displacement limit to the differences between the filled
and onsite projections, with every basis column retained. -/
theorem full_tower_limit [InnerProductSpace ℂ H] [Countable ι]
    (b : HilbertBasis ι ℂ H) (P : Spatial → H →L[ℂ] H) (Q : H →L[ℂ] H)
    (hs : ∀ k, Summable fun i => ‖(P k-Q) (b i)‖^2)
    (hi : Integrable (fun k => ∑' i, ‖(P k-Q) (b i)‖^2))
    (hm : ∀ p i, Measurable fun k => ‖(P (k+p)-P k) (b i)‖^2)
    {α : Type*} {l : Filter α} (p : α → Spatial) (hp : Tendsto (fun z => ‖p z‖) l atTop) :
    Tendsto (fun z => ∫ k, ∑' i, ‖(P (k+p z)-P k) (b i)‖^2) l
      (𝓝 (2 * ∫ k, ∑' i, ‖(P k-Q) (b i)‖^2)) := by
  let f := fun k => fun i => (P k-Q) (b i)
  have hF (k) : Memℓp (f k) 2 := by
    rw [memℓp_gen_iff (by norm_num : 0<(2:ℝ≥0∞).toReal)]
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hs k
  let F : Spatial → lp (fun _ : ι => H) 2 := fun k => ⟨f k,hF k⟩
  have eq (k) : ‖F k‖^2 = ∑' i, ‖(P k-Q) (b i)‖^2 := (column_square _).symm
  have sub (k q) : ‖F (k+q)-F k‖^2 = ∑' i, ‖(P (k+q)-P k) (b i)‖^2 := by
    rw [←column_square]
    apply tsum_congr
    intro i
    change ‖(P (k+q)-Q) (b i) - (P k-Q) (b i)‖^2 = _
    simp
  have iF : Integrable (fun k => ‖F k‖^2) := by simpa only [eq] using hi
  have mF (q) : AEStronglyMeasurable (fun k => ‖F (k+q)-F k‖^2) volume := by
    simp_rw [sub]
    apply Measurable.aestronglyMeasurable
    apply measurable_of_tendsto_metrizable' atTop (fun I : Finset ι =>
      Finset.measurable_sum I (fun i _ => hm q i))
    rw [tendsto_pi_nhds]
    intro k
    rw [←sub]
    have h := lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) (F (k+q)-F k)
    simp only [ENNReal.toReal_ofNat,Real.rpow_two] at h
    have e (i) : (F (k+q)-F k) i = (P (k+q)-P k) (b i) := by
      change (P (k+q)-Q) (b i) - (P k-Q) (b i) = _
      simp
    simp_rw [e] at h
    exact h
  simpa only [sub,eq] using displacement_limit F iF mF p hp

end UV.MassTower
