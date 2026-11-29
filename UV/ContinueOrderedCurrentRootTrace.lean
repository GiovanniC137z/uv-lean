import UV.ContinueOrderedCurrentRootWords

/-! Uniform joint charged four-momentum integrals of a complete rooted
word. The one-propagator case uses the actual grading cancellation; a
derivative on that propagator directly supplies two powers of frequency. -/

noncomputable section

open MeasureTheory Matrix Finset
open scoped SchwartzMap Matrix.Norms.L2Operator

namespace UV.SectorPlane

variable {Q : Type*} [MeasurableSpace Q] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
local notation "Mat" => Matrix ι ι ℂ
attribute [local instance] rootedSlotMeasurable rootedSlotBorel

omit [Nonempty ι] in
private theorem root_trace_integrate {m : ℝ} (hm : 0<m) (b c : ℝ) {A B : ℝ} (hA : 0≤A)
    (V : Spatial → Mat) (hV : Integrable V) (hB : (∫ k, ‖V k‖) ≤ B) (T : RootMomentum → ℂ)
    (ht : Measurable T) (h : ∀ x, ‖T x‖ ≤ A*((twoBandFrequencyBound m (x.1+b))*(twoBandFrequencyBound m (x.1+c))*‖V x.2‖)) :
    Integrable T ∧ (∫ x, ‖T x‖) ≤ A*(Real.pi/m)*B := by
  let f := fun t => twoBandFrequencyBound m (t+b)*twoBandFrequencyBound m (t+c)
  have hf := twoBand_frequency_product hm b c
  have hi := (hf.1.mul_prod hV.norm).const_mul A
  have hT := hi.mono' ht.aestronglyMeasurable (ae_of_all _ h)
  refine ⟨hT,(integral_mono hT.norm hi h).trans ?_⟩
  rw [integral_const_mul, integral_prod_mul f (fun k => ‖V k‖)]
  rw [mul_assoc A]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hf.2 hB (integral_nonneg fun _ => norm_nonneg _) (by positivity)) hA

inductive RootedClosedWord (Q : Type*) [MeasurableSpace Q] where
  | one (root : RootWilsonRoute Q) (carrier : RootCarrierRoute Q)
  | many (root : RootWilsonRoute Q) (j k : RootWordSlot Q) (tail : List (RootWordSlot Q))

def RootedClosedWord.value (W : RootedClosedWord Q) (H : RootedHopping ι) (m r : ℝ) (s : Q) (x : RootMomentum) : ℂ :=
  match W with
  | .one v j => (j.value H m r s x*v.value H.symbol s x.2).trace
  | .many v j k js => (j.value H m r s x*k.value H m r s x*rootWordTail H m r s x js*v.value H.symbol s x.2).trace

omit [Nonempty ι] in
theorem RootedClosedWord.measurable (W : RootedClosedWord Q) (H : RootedHopping ι) {m : ℝ} (hm : 0<m) {r : Q → ℝ} (hr : Measurable r) :
    Measurable (fun z : Q × RootMomentum => W.value H m (r z.1) z.1 z.2) := by
  have tr : Measurable (Matrix.trace : Mat → ℂ) := continuous_id.matrix_trace.measurable
  cases W with
  | one w j => exact tr.comp ((j.measurable H hm hr).mul (w.measurable H.symbol))
  | many w j k js => exact tr.comp ((((j.measurable H hm hr).mul (k.measurable H hm hr)).mul
      (root_tail_measurable H hm hr js)).mul (w.measurable H.symbol))

private theorem RootedHopping.uniformHamiltonian (H : RootedHopping ι) (m : ℝ) (k : Spatial) {r : ℝ} (hr : |r|≤1) :
    ‖((H.data k).scale r).hamiltonian m‖ ≤ |m|+SchwartzMap.seminorm ℝ 0 0 H.symbol := by
  apply (((H.data k).scale r).hamiltonian_bound m).trans
  apply add_le_add_left
  simp only [GradedHopping.scale,H.hopping,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans (H.symbol.norm_le_seminorm ℝ k)

private theorem root_one_pointwise (H : RootedHopping ι) {m : ℝ} (hm : 0<m) (w : RootWilsonRoute Q) (j : RootCarrierRoute Q) :
    ∃ A : ℝ, 0≤A ∧ ∀ r, |r| ≤ 1 → ∀ (s : Q) (x : RootMomentum),
      ‖(RootedClosedWord.one w j).value H m r s x‖ ≤ A*((twoBandFrequencyBound m (x.1+(j.shift s).1))*
        (twoBandFrequencyBound m (x.1+(j.shift s).1))*‖w.value H.symbol s x.2‖) := by
  let N := (Fintype.card ι:ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  cases hdirs : j.directions with
  | nil =>
    let D := |m|+SchwartzMap.seminorm ℝ 0 0 H.symbol
    have hD : 0≤D := add_nonneg (abs_nonneg _) (apply_nonneg _ _)
    refine ⟨N*D,mul_nonneg hN hD,fun r hr s x => ?_⟩
    let y := x+j.shift s
    let V := w.value H.symbol s x.2
    let A := (H.data y.2).scale r
    have hslot (k : Spatial) : H.beta*H.symbol k = -(H.symbol k*H.beta) := by
      simpa only [H.grading,H.hopping] using (H.data k).odd
    have hV : A.beta*V = -(V*A.beta) := by
      simpa only [A,GradedHopping.scale,H.grading,V,RootWilsonRoute.value] using
        graded_wilson_odd H.beta H.symbol hslot w.direction (w.base s) (fun i => w.photon i s) x.2
    simp only [RootedClosedWord.value,RootCarrierRoute.value,hdirs,rootedDirectional,RootedHopping.inverse]
    apply (A.contact_bound hm y.1 V hV).trans
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (H.uniformHamiltonian m y.2 hr) hN) (norm_nonneg V)) (sq_nonneg (twoBandFrequencyBound m y.1))
    exact h.trans_eq (by dsimp [y,N,D,V]; ring)
  | cons v vs =>
    obtain ⟨C,hC,hjet⟩ := H.positive_jet_bound hm v vs
    refine ⟨N*C,mul_nonneg hN hC,fun r hr s x => ?_⟩
    let y := x+j.shift s
    let V := w.value H.symbol s x.2
    have hj : ‖j.value H m r s x‖ ≤ C*(twoBandFrequencyBound m y.1)^2 := by
      simpa only [RootCarrierRoute.value,hdirs] using hjet r hr y
    apply (graded_slot_trace_norm _).trans
    apply (mul_le_mul_of_nonneg_left (norm_mul_le _ _) hN).trans
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj (norm_nonneg V)) hN).trans_eq (by dsimp [N,y,V]; ring)

theorem RootedClosedWord.uniform (W : RootedClosedWord Q) (H : RootedHopping ι) {m : ℝ} (hm : 0<m) :
    ∃ B : ℝ, 0≤B ∧ ∀ r, |r| ≤ 1 → ∀ s, Integrable (W.value H m r s) ∧ (∫ x, ‖W.value H m r s x‖) ≤ B := by
  have hpoint (W : RootedClosedWord Q) (r : ℝ) (s : Q) : Measurable (W.value H m r s) :=
    Measurable.of_uncurry_left (f := W.value H m r) (x := s)
      (W.measurable H hm (r := fun _ => r) measurable_const)
  cases W with
  | one w j =>
    obtain ⟨A,hA,h⟩ := root_one_pointwise H hm w j
    refine ⟨A*(Real.pi/m)*(∫ k, ‖iteratedFDeriv ℝ w.order H.symbol k‖),by positivity,fun r hr s => ?_⟩
    exact root_trace_integrate hm _ _ hA (w.value H.symbol s) (w.uniform H.symbol s).2.1
      (w.uniform H.symbol s).2.2 _ (hpoint _ _ _) (h r hr s)
  | many w j k js =>
    obtain ⟨J,hJ,hj⟩ := j.uniform H hm
    obtain ⟨K,hK,hk⟩ := k.uniform H hm
    obtain ⟨D,hD,hd⟩ := root_tail_uniform H hm js
    let C := (Fintype.card ι:ℝ)*J*K*D
    have hC : 0≤C := by dsimp [C]; positivity
    refine ⟨C*(Real.pi/m)*(∫ k, ‖iteratedFDeriv ℝ w.order H.symbol k‖),by positivity,fun r hr s => ?_⟩
    apply root_trace_integrate hm (j.carrier.shift s).1 (k.carrier.shift s).1 hC (w.value H.symbol s) (w.uniform H.symbol s).2.1
      (w.uniform H.symbol s).2.2 _ (hpoint _ _ _)
    intro x
    let V := w.value H.symbol s x.2
    let F := twoBandFrequencyBound m
    have hF (z) : 0 ≤ F z := by unfold F twoBandFrequencyBound; positivity
    have h₁ := (norm_mul_le _ _).trans (mul_le_mul (hj r hr s x) (hk r hr s x) (norm_nonneg _) (mul_nonneg hJ (hF _)))
    have h₂ := (norm_mul_le _ _).trans (mul_le_mul h₁ (hd r hr s x) (norm_nonneg _)
      (mul_nonneg (mul_nonneg hJ (hF _)) (mul_nonneg hK (hF _))))
    exact (graded_slot_trace_norm _).trans ((mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right h₂ (norm_nonneg V))) (Nat.cast_nonneg _)).trans_eq (by dsimp [C,V]; ring))

end UV.SectorPlane
