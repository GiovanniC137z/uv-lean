import UV.ContinueOrderedHopAveragedFourier

/-! The original two-slot trace, with its actual alternation of the onsite
inverses. The zero-duration values of the two Fourier representatives may
differ only on null hyperplanes of the based closure integration. -/

noncomputable section
open MeasureTheory Set Finset

namespace UV.SectorPlane

def orderedHopBand (s : Bool) (j : ℕ) : Bool := if j%2=0 then s else !s

private theorem next_band (s : Bool) (j : ℕ) : orderedHopBand s (j+1) = orderedHopBand (!s) j := by
  by_cases hj : j%2=0
  · simp [orderedHopBand,hj,show (j+1)%2 ≠ 0 by omega]
  · simp [orderedHopBand,hj,show (j+1)%2 = 0 by omega]

theorem orderedHop_flip_entry {ι : Type*} (A : ι → Bool → ℂ) (L : List ι) (s t : Bool) :
    orderedHopFlipWord A L s t = if t=orderedHopBand s L.length then
      ∏ j : Fin L.length, A (L.get j) (orderedHopBand s j) else 0 := by
  induction L generalizing s with
  | nil => by_cases h : t=s <;> simp [orderedHopFlipWord,orderedHopBand,h,Ne.symm]
  | cons k L ih =>
    have he : orderedHopFlipWord A (k::L) s t = A k s * orderedHopFlipWord A L (!s) t := by
      cases s <;> simp [orderedHopFlipWord,orderedHopFlipMatrix,Matrix.mul_apply]
    rw [he,ih]
    have hz : orderedHopBand s 0 = s := by simp [orderedHopBand]
    change (A k s * _) = if t = orderedHopBand s (L.length+1) then ∏ j : Fin (L.length+1), A ((k::L).get j) (orderedHopBand s j) else 0
    rw [next_band,Fin.prod_univ_succ]
    simp only [List.get_cons_zero,Fin.val_zero,Fin.val_succ,hz,next_band]
    split <;> simp

theorem orderedHop_even_trace {ι : Type*} (A : ι → Bool → ℂ) (L : List ι) (h : L.length%2=0) :
    (orderedHopFlipWord A L).trace =
      ∑ s : Bool, ∏ j : Fin L.length, A (L.get j) (orderedHopBand s j) := by
  rw [Matrix.trace]
  apply sum_congr rfl
  intro s _
  simp only [Matrix.diag_apply,orderedHop_flip_entry,orderedHopBand,h,if_true]

def orderedHopSignedMass (m : ℝ) (s : Bool) := if s then m else -m

theorem orderedHop_abs_signed_mass {m : ℝ} (hm : 0<m) (s : Bool) : |orderedHopSignedMass m s| = m := by
  cases s <;> simp [orderedHopSignedMass,abs_of_pos hm]

theorem orderedHop_bare_oriented {m : ℝ} (hm : 0<m) (σ : ℝ) (s : Bool) (u : OrderedHopStep) (hu : u.1 ≠ 0) :
    hoppingSlotDensity (HoppingPlacement.barePair (orderedHopSignedMass m s)) σ u =
      (orderedHopOrientedWeight m σ s u : ℂ) := by
  rw [hoppingSlotDensity,orderedHop_bare_spatial]
  cases s <;> rcases lt_or_gt_of_ne hu with h|h <;>
    simp [HoppingPlacement.barePair,orderedHopSignedMass,orderedHop_unmarked_carrier,
      orderedHopOrientedWeight,orderedHopDensity,hm,not_lt.mpr hm.le,h,h.le,not_le_of_gt h,not_lt_of_ge h.le,
      abs_of_pos,abs_of_neg]

private theorem temporal_zero_null (n : ℕ) :
    ∀ᵐ x : Fin (n+1) → ℝ, ∀ j : Fin (n+2), (Fin.cons (α := fun _ => ℝ) (-(∑ i, x i)) x) j ≠ 0 := by
  apply ae_all_iff.mpr
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · filter_upwards [UV.normal_sum_ne_ae n 0] with x hx
    simpa only [Fin.cons_zero,neg_ne_zero] using hx
  · have h : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin (n+1) => (volume:Measure ℝ)) i).ae h

theorem orderedHop_all_intervals_nonzero_ae (n : ℕ) :
    ∀ᵐ d : Fin (n+1) → OrderedHopStep, ∀ j, (orderedHopStepAt d j).1 ≠ 0 := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ Spatial (Fin (n+1))
  have he := volume_measurePreserving_arrowProdEquivProdArrow ℝ Spatial (Fin (n+1))
  have h : ∀ᵐ w : (Fin (n+1) → ℝ) × (Fin (n+1) → Spatial),
      ∀ j : Fin (n+2), (Fin.cons (α := fun _ => ℝ) (-(∑ i, w.1 i)) w.1) j ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (temporal_zero_null n)
  filter_upwards [he.quasiMeasurePreserving.ae h] with d hd
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa only [orderedHopStepAt,Fin.cons_zero,orderedHopClosingStep,Prod.fst_neg,Prod.fst_sum] using hd 0
  · exact hd i.succ

/-- At zero background, the even ordered logarithm coefficient is almost
everywhere precisely the sum of the two physical charged words. -/
theorem orderedHop_log_word_two_bands {n : ℕ} {m : ℝ} (hm : 0<m) (he : (n+2)%2=0) (σ g : ℝ) :
    ∀ᵐ d : Fin (n+1) → OrderedHopStep,
      orderedHopLogWord m σ g (fun _ _ _ => 0) d =
        (((-1:ℝ)^(n+1)*g^(n+2)/(n+2:ℝ)) : ℂ) *
        ∑ s : Bool, ∏ j : Fin (n+2), hoppingSlotDensity (HoppingPlacement.barePair
          (orderedHopSignedMass m (orderedHopBand s j))) σ (orderedHopStepAt d j) := by
  filter_upwards [orderedHop_all_intervals_nonzero_ae n] with d hd
  have h : (List.ofFn (id : Fin (n+2) → Fin (n+2))).length%2=0 := by simpa only [List.length_ofFn] using he
  rw [orderedHopLogWord,orderedHop_even_trace _ _ h]
  congr 1
  · push_cast; ring
  · apply sum_congr rfl
    intro s _
    let e := finCongr (List.length_ofFn (f := (id : Fin (n+2) → Fin (n+2))))
    apply Fintype.prod_equiv e
    intro j
    have hj : (List.ofFn (id : Fin (n+2) → Fin (n+2))).get j = e j := by
      simp only [List.get_eq_getElem,List.getElem_ofFn,id_eq]; rfl
    rw [hj]
    simp only [orderedHopPhasedWeight,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,
      orderedHop_bare_oriented hm σ _ _ (hd (e j))]
    rfl

end UV.SectorPlane
