import UV.ContinueOrderedHopSourceExpansion

/-! Configuration-space domination of the actual interpolation words by the
closed path moment envelope. -/

noncomputable section
open MeasureTheory Finset Set
open scoped RealInnerProductSpace

namespace UV.SectorPlane

theorem HoppingSlotInsertion.continuous_factor (i : HoppingSlotInsertion) : Continuous i.factor := by
  cases i with
  | timeShift β => exact (opening_fourier_wave_continuous β).comp continuous_fst
  | spaceShift b => unfold factor twoBandDisplacementWave; fun_prop
  | pulse ν => exact (orderedHop_pulse_continuous ν).comp continuous_fst
  | timeDerivative => unfold factor; fun_prop
  | link v q => exact (orderedHop_line_continuous v q).comp continuous_snd

theorem HoppingPlacement.continuous_eval {N : ℕ} (A : HoppingPlacement N) : Continuous A.eval := by
  unfold eval
  apply continuous_const.mul
  induction A.insertions with
  | nil => exact continuous_const
  | cons x L ih => exact (x.2.continuous_factor.comp (continuous_apply x.1)).mul ih

theorem orderedHop_length_sum {n : ℕ} (d : Fin n → OrderedHopStep) :
    ∑ j, orderedHopLength (orderedHopStepAt d j) = orderedHopPathLength d := by
  rw [Fin.sum_univ_succ]; rfl

private theorem insertion_factor_bound (i : HoppingSlotInsertion) (u : OrderedHopStep) (L : ℝ)
    (hL : orderedHopLength u ≤ L) : ‖i.factor u‖ ≤ (1+L)^i.grade := by
  have ht : |u.1| ≤ L := (le_add_of_nonneg_right (norm_nonneg u.2)).trans hL
  have hz : ‖u.2‖ ≤ L := (le_add_of_nonneg_left (abs_nonneg u.1)).trans hL
  cases i with
  | timeShift β => simp [HoppingSlotInsertion.grade,HoppingSlotInsertion.factor,opening_fourier_wave_norm]
  | spaceShift b => simp [HoppingSlotInsertion.grade,HoppingSlotInsertion.factor,twoBand_displacement_wave_norm]
  | pulse ν =>
    simpa only [HoppingSlotInsertion.grade,HoppingSlotInsertion.factor,pow_one] using
      (hopping_pulse_norm ν u.1).trans (by linarith : |u.1| ≤ 1+L)
  | timeDerivative =>
    simp only [HoppingSlotInsertion.grade,HoppingSlotInsertion.factor,pow_one,norm_mul,Complex.norm_I,
      one_mul,Complex.norm_real,Real.norm_eq_abs]
    linarith
  | link v q =>
    simpa only [HoppingSlotInsertion.grade,HoppingSlotInsertion.factor,pow_one] using
      (orderedHop_line_norm v q u.2).trans (by linarith : ‖u.2‖ ≤ 1+L)

theorem HoppingPlacement.return_bound {n : ℕ} (A : HoppingPlacement (n+1)) (d : Fin n → OrderedHopStep) :
    ‖A.eval (orderedHopStepAt d)‖ ≤ ‖A.coefficient‖*(1+orderedHopPathLength d)^A.grade := by
  let L := orderedHopPathLength d
  have non : 0 ≤ 1+L := by have := orderedHop_path_length_nonneg d; dsimp [L]; linarith
  have hb (j : Fin (n+1)) : orderedHopLength (orderedHopStepAt d j) ≤ L := by
    change _ ≤ orderedHopPathLength d
    rw [←orderedHop_length_sum]
    exact single_le_sum (fun i _ => add_nonneg (abs_nonneg (orderedHopStepAt d i).1) (norm_nonneg (orderedHopStepAt d i).2)) (mem_univ j)
  rw [HoppingPlacement.eval,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  change ‖(A.insertions.map (fun e => e.2.factor (orderedHopStepAt d e.1))).prod‖ ≤
    (1+L)^(A.insertions.map fun e => e.2.grade).sum
  induction A.insertions with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,norm_mul,pow_add]
    exact mul_le_mul (insertion_factor_bound e.2 _ L (hb e.1)) ih (norm_nonneg _) (pow_nonneg non _)

theorem orderedHop_bare_spatial (s σ : ℝ) (z : Spatial) :
    (HoppingPlacement.barePair s).2.positionDensity σ z = (twoBandDisplacementDensity σ z : ℂ) := by
  simp [HoppingPlacement.barePair,HoppingSpatialSlot.positionDensity,twoBandFourierLinkKernel,
    twoBandDisplacementWave,twoBand_link_variations_eval]

theorem orderedHop_bare_measurable (s σ : ℝ) :
    Measurable (hoppingSlotDensity (HoppingPlacement.barePair s) σ) := by
  change Measurable (fun u : OrderedHopStep => hoppingSlotDensity (HoppingPlacement.barePair s) σ u)
  simp only [hoppingSlotDensity,orderedHop_bare_spatial]
  apply Measurable.mul ((HoppingCarrierSlot.position_measurable _).comp measurable_fst)
  unfold twoBandDisplacementDensity
  fun_prop

theorem orderedHop_bare_bound {s m σ : ℝ} (hm : 0<m) (hσ : 0<σ) (hs : |s|=m) (u : OrderedHopStep) :
    ‖hoppingSlotDensity (HoppingPlacement.barePair s) σ u‖ ≤ orderedHopDensity m σ u := by
  have hn : s ≠ 0 := abs_ne_zero.mp (hs ▸ hm.ne')
  have ht := orderedHop_carrier_density_bound (HoppingPlacement.barePair s).1 hn u.1
  have hd : 0 ≤ twoBandDisplacementDensity σ u.2 := by unfold twoBandDisplacementDensity; positivity
  rw [hoppingSlotDensity,norm_mul,orderedHop_bare_spatial,Complex.norm_real,Real.norm_of_nonneg hd]
  apply mul_le_mul_of_nonneg_right _ hd
  simpa only [HoppingPlacement.barePair,HoppingCarrierSlot.degree,List.length_nil,zero_add,pow_zero,mul_one,hs] using ht

end UV.SectorPlane
