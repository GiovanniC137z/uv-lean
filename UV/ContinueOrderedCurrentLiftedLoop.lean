import UV.ContinueOrderedCurrentLogFourier
import UV.ContinueOrderedHopVolume

/-! Fourier insertions on an individual lifted winding. A lifted path
has net spatial displacement equal to its lattice winding. Every current
is evaluated on its actual signed intervals and straight spatial hops. -/

noncomputable section
open MeasureTheory Finset
open scoped RealInnerProductSpace
namespace UV.SectorPlane.OrderedTwoBandPath

open HoppingPlacement

def windingSteps {n : ℕ} (L : ℝ) (w : OrderedHopWinding) (d : Fin n → OrderedHopStep) : Fin (n+1) → OrderedHopStep :=
  Fin.cons (orderedHopWindClose L w d) d

theorem winding_steps_zero {n : ℕ} (L : ℝ) (d : Fin n → OrderedHopStep) :
    windingSteps L 0 d = orderedHopStepAt d := by rw [windingSteps,orderedHop_wind_zero]; rfl

theorem winding_steps_length {n : ℕ} (L : ℝ) (w : OrderedHopWinding) (d : Fin n → OrderedHopStep) :
    ∑ j, orderedHopLength (windingSteps L w d j) = orderedHopWindLength L w d := by
  rw [Fin.sum_univ_succ]
  rfl

theorem winding_steps_continuous {n : ℕ} (L : ℝ) (w : OrderedHopWinding) :
    Continuous (windingSteps (n := n) L w) := by
  apply continuous_pi
  intro j
  refine Fin.cases ?_ (fun k => continuous_apply k) j
  change Continuous (fun d : Fin n → OrderedHopStep => ((orderedHopClosingStep d).1,
    orderedHopLattice L w + (orderedHopClosingStep d).2))
  exact continuous_orderedHopClosingStep.fst.prodMk (continuous_const.add continuous_orderedHopClosingStep.snd)

def liftedCurrent {N : ℕ} (mk : ElectricMark) (z : Fin N → OrderedHopStep) : ℂ :=
  ∑ j, (ordinaryTerm j mk).eval z

theorem lifted_current_continuous {N : ℕ} (mk : ElectricMark) :
    Continuous (liftedCurrent (N := N) mk) :=
  continuous_finset_sum _ fun j _ => (ordinaryTerm j mk).continuous_eval

private theorem ordinary_step_bound {N : ℕ} (mk : ElectricMark) (j : Fin N) (z : Fin N → OrderedHopStep) :
    ‖(ordinaryTerm j mk).eval z‖ ≤ orderedHopLength (z j) := by
  rcases mk with ⟨ν,p,pol⟩
  cases pol with
  | density =>
    simp only [ordinaryTerm,eval_combine,eval_prefix,eval_atSlot,HoppingSlotInsertion.factor,
      norm_mul,norm_prod,opening_fourier_wave_norm,twoBand_displacement_wave_norm,prod_const_one,one_mul]
    exact (hopping_pulse_norm _ _).trans (le_add_of_nonneg_right (norm_nonneg _))
  | spatial u =>
    simp only [ordinaryTerm,eval_scale,eval_combine,eval_prefix,eval_atSlot,HoppingSlotInsertion.factor,
      norm_mul,norm_neg,Complex.norm_I,norm_prod,opening_fourier_wave_norm,twoBand_displacement_wave_norm,
      prod_const_one,one_mul]
    exact (orderedHop_line_norm _ _ _).trans (le_add_of_nonneg_left (abs_nonneg _))

theorem lifted_current_bound {N : ℕ} (mk : ElectricMark) (z : Fin N → OrderedHopStep) :
    ‖liftedCurrent mk z‖ ≤ ∑ j, orderedHopLength (z j) :=
  (norm_sum_le _ _).trans (sum_le_sum fun j _ => ordinary_step_bound mk j z)

/-- At zero winding the lifted insertions recover the already defined
complete current on the based path, including a zero-frequency scalar. -/
theorem lifted_current_return {n : ℕ} (mk : ElectricMark) (d : Fin n → OrderedHopStep) :
    liftedCurrent mk (orderedHopStepAt d) = mk.current (returnPath d) := by
  let P := returnPath d
  have hi (j : Fin (n+1)) := P.hard_term j mk
  simp only [P,return_baseWave,one_mul,funext (return_hopVector d)] at hi
  rcases mk with ⟨ν,p,pol⟩
  cases pol with
  | density =>
    change (∑ j, _) = ∑ j ∈ range (n+1), spatialWave p (P.position j)*P.pulse j ν
    rw [←Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun j _ => (hi j).symm
  | spatial u =>
    change (∑ j, _) = ∑ j ∈ range (n+1), (⟪u.val,P.step j⟫:ℂ)*P.hopWave j ν p
    rw [←Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun j _ => (hi j).symm

def liftedLogWord {n : ℕ} (m σ g : ℝ) (z : Fin (n+1) → OrderedHopStep) : ℂ :=
  ((((-1:ℝ)^n*g^(n+1)/(n+1:ℝ)) : ℝ) : ℂ) *
    (orderedHopFlipWord (fun j s => (orderedHopOrientedWeight m σ s (z j) : ℂ)) (List.ofFn id)).trace

theorem lifted_log_return {n : ℕ} (m σ g : ℝ) (d : Fin n → OrderedHopStep) :
    liftedLogWord m σ g (orderedHopStepAt d) = orderedHopLogWord m σ g (fun _ _ _ => 0) d := by
  have h : orderedHopPhasedWeight m σ (fun _ _ _ => 0) d =
      fun j s => (orderedHopOrientedWeight m σ s (orderedHopStepAt d j) : ℂ) := by
    funext j s
    simp [orderedHopPhasedWeight]
  rw [liftedLogWord,orderedHopLogWord,h]

theorem lifted_log_measurable {n : ℕ} (m σ g : ℝ) : Measurable (liftedLogWord (n := n) m σ g) := by
  let slots := fun (z : Fin (n+1) → OrderedHopStep) (j : Fin (n+1)) (s : Bool) =>
    (orderedHopOrientedWeight m σ s (z j) : ℂ)
  let word := List.ofFn (id : Fin (n+1) → Fin (n+1))
  have he (s : Bool) : Measurable (fun z => orderedHopFlipWord (slots z) word s s) := by
    simp only [orderedHop_flip_entry]
    split_ifs
    · exact measurable_prod _ (fun j _ => Complex.continuous_ofReal.measurable.comp
        ((orderedHop_oriented_measurable _ _ _).comp (measurable_pi_apply _)))
    · exact measurable_const
  exact measurable_const.mul (show Measurable (fun z => (orderedHopFlipWord (slots z) word).trace) by
    simpa only [Matrix.trace,Fintype.sum_bool,Matrix.diag_apply] using (he true).add (he false))

theorem lifted_log_bound {n : ℕ} {σ : ℝ} (hσ : 0<σ) (m g : ℝ) (z : Fin (n+1) → OrderedHopStep) :
    ‖liftedLogWord m σ g z‖ ≤ 2*|g|^(n+1)*∏ j, orderedHopDensity m σ (z j) := by
  have h (j : Fin (n+1)) (s : Bool) : ‖(orderedHopOrientedWeight m σ s (z j) : ℂ)‖ ≤ orderedHopDensity m σ (z j) := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using orderedHop_oriented_bound hσ m s (z j)
  have hT := orderedHop_flip_trace_bound h (List.ofFn id)
  simp only [List.map_ofFn,Function.comp_id,Fin.prod_ofFn] at hT
  rw [liftedLogWord,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,abs_pow,abs_pow,
    abs_neg,abs_one,one_pow,one_mul,abs_of_pos (show 0<(n+1:ℝ) by positivity)]
  have hle : |g|^(n+1)/(n+1:ℝ) ≤ |g|^(n+1) := div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact (mul_le_mul hle hT (norm_nonneg _) (by positivity)).trans_eq (by ring)

end UV.SectorPlane.OrderedTwoBandPath
