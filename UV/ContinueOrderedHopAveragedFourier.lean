import UV.ContinueOrderedHopPlacementEnvelope

/-! Fubini between the genuine closed-path integration and all independent
endpoint interpolation parameters. The proof uses the actual ordered hop
density and its polynomial moments. -/

noncomputable section
open MeasureTheory Finset Set
open scoped RealInnerProductSpace

namespace UV.SectorPlane.OrderedTwoBandPath
open HoppingPlacement

def hoppingInterpolationCube (M : ℕ) : Measure (Fin M → ℝ × ℝ) := Measure.pi (fun _ => hoppingSquare)
instance (M : ℕ) : IsProbabilityMeasure (hoppingInterpolationCube M) := by
  unfold hoppingInterpolationCube; infer_instance

theorem in_interpolation_cube (M : ℕ) :
    ∀ᵐ r ∂hoppingInterpolationCube M, ∀ i, (r i).1 ∈ Icc (0:ℝ) 1 := by
  have hi : ∀ᵐ r ∂hoppingSquare, r.1 ∈ Icc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  exact ae_all_iff.mpr fun j => (MeasureTheory.Measure.quasiMeasurePreserving_eval (fun _ : Fin M => hoppingSquare) j).ae hi

private def bareProduct {n : ℕ} (sign : Fin (n+1) → ℝ) (σ : ℝ) (d : Fin n → OrderedHopStep) :=
  ∏ j, hoppingSlotDensity (barePair (sign j)) σ (orderedHopStepAt d j)

private theorem bare_meas {n : ℕ} (sign : Fin (n+1) → ℝ) (σ : ℝ) : Measurable (bareProduct sign σ) :=
  Finset.measurable_prod _ fun j _ => (orderedHop_bare_measurable _ _).comp (orderedHop_stepAt_continuous j).measurable

private theorem bare_bound {n : ℕ} {s : Fin (n+1) → ℝ} {m σ : ℝ} (hm : 0<m) (hσ : 0<σ)
    (hMass : ∀ j, |s j|=m) (d : Fin n → OrderedHopStep) : ‖bareProduct s σ d‖ ≤ orderedHopReturnDensity m σ d := by
  rw [bareProduct,norm_prod,←orderedHop_return_eq_prod]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => orderedHop_bare_bound hm hσ (hMass j) _)

private theorem fixed_order_moment {n M : ℕ} {m σ : ℝ} (hm : 0<m) (hσ : 0<σ) :
    Integrable (fun d : Fin n → OrderedHopStep => (1+orderedHopPathLength d)^M * orderedHopReturnDensity m σ d) := by
  let η := min m (orderedHopPrecision σ)/2
  have hp := orderedHop_precision_pos hσ
  have hη : 0<η := half_pos (lt_min hm hp)
  have hηm : η<m := by have := min_le_left m (orderedHopPrecision σ); dsimp [η]; linarith [lt_min hm hp]
  have hηa : η<orderedHopPrecision σ := by have := min_le_right m (orderedHopPrecision σ); dsimp [η]; linarith [lt_min hm hp]
  have he : (orderedHopPathEnvelope (n := n) m σ 1 0 M) =
      (fun d => (1+orderedHopPathLength d)^M*orderedHopReturnDensity m σ d) := by
    funext d; simp [orderedHopPathEnvelope]
  rw [←he]
  exact
    (orderedHop_path_moment_integral (g := 1) hσ hη hηm hηa 0 M n).1

private theorem placed_joint {n M : ℕ} (mks : Fin M → ElectricMark) (a : Fin M → Fin (n+1))
    (c : (i : Fin M) → EndpointChoice (a i)) {s : Fin (n+1) → ℝ} {m σ : ℝ}
    (hm : 0<m) (hσ : 0<σ) (hmass : ∀ j, |s j|=m) :
    Integrable (fun x : (Fin M → ℝ × ℝ) × (Fin n → OrderedHopStep) =>
      (combinedTerm mks a c x.1).eval (orderedHopStepAt x.2) * bareProduct s σ x.2)
      ((hoppingInterpolationCube M).prod volume) := by
  let F := fun (r : Fin M → ℝ × ℝ) (d : Fin n → OrderedHopStep) =>
    (combinedTerm mks a c r).eval (orderedHopStepAt d)
  have hF : Measurable (Function.uncurry F) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro d
      simp only [F,combined_eval]
      exact continuous_finset_prod _ fun i _ => ((mks i).continuous_placed (a i) (c i) _).comp (continuous_apply i)
    · intro r; exact (HoppingPlacement.continuous_eval _).measurable.comp
        (continuous_pi fun j => orderedHop_stepAt_continuous j).measurable
  refine ((fixed_order_moment (M := 2*M) hm hσ).comp_snd (hoppingInterpolationCube M)).mono'
    (hF.mul ((bare_meas s σ).comp measurable_snd)).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (in_interpolation_cube M)] with x hx
  obtain ⟨hd,hC⟩ := combined_budget mks a c x.1 hx
  rw [norm_mul]
  have hlen := orderedHop_path_length_nonneg x.2
  have hB := (HoppingPlacement.return_bound (combinedTerm mks a c x.1) x.2).trans
    (mul_le_mul hC (pow_le_pow_right₀ (by linarith : 1 ≤ 1+orderedHopPathLength x.2) hd)
      (pow_nonneg (by linarith) _) zero_le_one)
  exact mul_le_mul (by simpa only [one_mul] using hB) (bare_bound hm hσ hmass x.2)
    (norm_nonneg _) (pow_nonneg (by linarith) _)

/-- The path integral of a physically placed source term equals its averaged
charged Fourier word. Neither side uses any unevaluated inversion premise. -/
theorem placement_averaged_fourier {n M : ℕ} (mks : Fin M → ElectricMark) (a : Fin M → Fin (n+2))
    (c : (i : Fin M) → EndpointChoice (a i)) {s : Fin (n+2) → ℝ} {m σ : ℝ}
    (hm : 0<m) (hσ : 0<σ) (hmass : ∀ j, |s j|=m) :
    (∫ d : Fin (n+1) → OrderedHopStep, (∫ r, (combinedTerm mks a c r).eval (orderedHopStepAt d)
      ∂hoppingInterpolationCube M) * (∏ j, hoppingSlotDensity (barePair (s j)) σ (orderedHopStepAt d j))) =
      ∫ r, (combinedTerm mks a c r).coefficient * (((2*Real.pi)^4)⁻¹ •
        (∫ p, ((combinedTerm mks a c r).chargedLoop s).word 1 σ p)) ∂hoppingInterpolationCube M := by
  let A := fun r => combinedTerm mks a c r
  let X := fun r (d : Fin (n+1) → OrderedHopStep) => (A r).eval (orderedHopStepAt d)*bareProduct s σ d
  calc
    _ = ∫ d, ∫ r, X r d ∂hoppingInterpolationCube M := by simp only [X,A,bareProduct,integral_mul_const]
    _ = ∫ r, ∫ d, X r d ∂volume ∂hoppingInterpolationCube M :=
      (integral_integral_swap (f := X) (placed_joint mks a c hm hσ hmass)).symm
    _ = _ := by
      apply integral_congr_ae (ae_of_all _ fun r => ?_)
      have he := (A r).fourier hm hσ (fun j => barePair (s j)) hmass
      change (∫ d, (A r).eval (orderedHopStepAt d)*∏ j, hoppingSlotDensity _ σ (orderedHopStepAt d j)) = _
      rw [←he]
      simp only [HoppingFourierLoop.word,Complex.ofReal_one,one_pow,one_mul,chargedLoop,
        Complex.ofReal_prod,prod_mul_distrib,A]

/-- The entire fixed signed-slot loop with all complete source-current
insertions is the finite sum of its physically derived, averaged charged
Fourier words. The closure integral is Lebesgue in all relative variables. -/
theorem complete_loop_fourier {n M : ℕ} (mks : Fin M → ElectricMark)
    {s : Fin (n+2) → ℝ} {m σ : ℝ} (hm : 0<m) (hσ : 0<σ) (hmass : ∀ j, |s j|=m) :
    (∫ d : Fin (n+1) → OrderedHopStep, (∏ i, (mks i).current (returnPath d)) *
      ∏ j, hoppingSlotDensity (barePair (s j)) σ (orderedHopStepAt d j)) =
      (∏ i, ((min 1 (mks i).routingRadius : ℝ):ℂ)) * ∑ a : Fin M → Fin (n+2),
        ∑ c : (i : Fin M) → EndpointChoice (a i), ∫ r, (combinedTerm mks a c r).coefficient *
          (((2*Real.pi)^4)⁻¹ • (∫ p, ((combinedTerm mks a c r).chargedLoop s).word 1 σ p))
          ∂hoppingInterpolationCube M := by
  let B := bareProduct s σ
  let H := fun (a : Fin M → Fin (n+2)) (c : (i : Fin M) → EndpointChoice (a i)) (d : Fin (n+1) → OrderedHopStep) =>
    (∫ r, (combinedTerm mks a c r).eval (orderedHopStepAt d) ∂hoppingInterpolationCube M)*B d
  have hH (a c) : Integrable (H a c) := by
    have h := (placed_joint mks a c hm hσ hmass).integral_prod_right
    simpa only [H,B,integral_mul_const] using h
  have he (d : Fin (n+1) → OrderedHopStep) :
      (∏ i, (mks i).current (returnPath d))*B d = (∏ i, ((min 1 (mks i).routingRadius : ℝ):ℂ)) *
        ∑ a : Fin M → Fin (n+2), ∑ c : (i : Fin M) → EndpointChoice (a i), H a c d := by
    rw [return_current_placement_expansion,mul_assoc,Finset.sum_mul]
    simp only [Finset.sum_mul,H,hoppingInterpolationCube]
  change (∫ d, (∏ i, (mks i).current (returnPath d))*B d) = _
  simp_rw [he]
  rw [integral_const_mul,integral_finset_sum _ (fun a _ => integrable_finset_sum _ (fun c _ => hH a c))]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [integral_finset_sum _ (fun c _ => hH a c)]
  exact sum_congr rfl fun c _ => placement_averaged_fourier mks a c hm hσ hmass

theorem complete_loop_integrable {n M : ℕ} (mks : Fin M → ElectricMark)
    {s : Fin (n+2) → ℝ} {m σ : ℝ} (hm : 0<m) (hσ : 0<σ) (hmass : ∀ j, |s j|=m) :
    Integrable (fun d : Fin (n+1) → OrderedHopStep => (∏ i, (mks i).current (returnPath d)) *
      ∏ j, hoppingSlotDensity (barePair (s j)) σ (orderedHopStepAt d j)) := by
  let B := bareProduct s σ
  let H := fun (a : Fin M → Fin (n+2)) (c : (i : Fin M) → EndpointChoice (a i)) (d : Fin (n+1) → OrderedHopStep) =>
    (∫ r, (combinedTerm mks a c r).eval (orderedHopStepAt d) ∂hoppingInterpolationCube M)*B d
  have hH (a c) : Integrable (H a c) := by
    have h := (placed_joint mks a c hm hσ hmass).integral_prod_right
    simpa only [H,B,integral_mul_const] using h
  let C := ∏ i, ((min 1 (mks i).routingRadius : ℝ):ℂ)
  have hi := (integrable_finset_sum univ (fun a _ => integrable_finset_sum univ (fun c _ => hH a c))).const_mul C
  apply hi.congr (Filter.Eventually.of_forall fun d => ?_)
  change C*(∑ a : Fin M → Fin (n+2), ∑ c : (i : Fin M) → EndpointChoice (a i), H a c d) = _*B d
  rw [return_current_placement_expansion,mul_assoc,Finset.sum_mul]
  simp only [Finset.sum_mul,H,hoppingInterpolationCube,C]

end UV.SectorPlane.OrderedTwoBandPath
