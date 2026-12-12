import UV.CTRootedTorusBase

/-! The shifted lattice trace retains the grading cancellation at
one contact, including the unmarked root of a λ derivative. All
constants are uniform in the interpolation coordinate and shifts. -/

noncomputable section
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator SchwartzMap

namespace UV.SectorPlane

variable {Q ι : Type*} [MeasurableSpace Q] [Fintype ι] [DecidableEq ι] [Nonempty ι]

private theorem RootedHopping.torusHamiltonian (H : RootedHopping ι) (m : ℝ) (k : Spatial) {r : ℝ} (hr : |r|≤1) :
    ‖((H.data k).scale r).hamiltonian m‖ ≤ |m|+SchwartzMap.seminorm ℝ 0 0 H.symbol := by
  apply (((H.data k).scale r).hamiltonian_bound m).trans
  apply add_le_add_left
  simp only [GradedHopping.scale,H.hopping,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans (H.symbol.norm_le_seminorm ℝ k)

private theorem torus_one_pointwise (H : RootedHopping ι) {m : ℝ} (hm : 0<m) (w : RootWilsonRoute Q) (j : RootCarrierRoute Q) :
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
      (mul_le_mul_of_nonneg_left (H.torusHamiltonian m y.2 hr) hN) (norm_nonneg V)) (sq_nonneg (twoBandFrequencyBound m y.1))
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

theorem RootedClosedWord.torus_uniform (W : RootedClosedWord Q) (M : GradedMatterModel ι) :
    ∃ B : ℝ, ∀ r, |r| ≤ 1 → ∀ s,
      Integrable (fun x => W.value M.rooted M.mass r s (M.chargedPoint x)) gradedChargedMeasure ∧
      (∫ x, ‖W.value M.rooted M.mass r s (M.chargedPoint x)‖ ∂gradedChargedMeasure) ≤ B := by
  let H := M.rooted
  let m := M.mass
  have hm : 0 < m := M.mass_pos
  have hpoint (W : RootedClosedWord Q) (r : ℝ) (s : Q) : Measurable (W.value H m r s) :=
    Measurable.of_uncurry_left (f := W.value H m r) (x := s)
      (W.measurable H hm (r := fun _ => r) measurable_const)
  cases W with
  | one w j =>
    obtain ⟨A,hA,h⟩ := torus_one_pointwise H hm w j
    obtain ⟨B,_,hB⟩ := w.torus M
    refine ⟨A*(Real.pi/m)*B,fun r hr s => ?_⟩
    exact ct_torus_integrate M w s (hB s).1 (hB s).2 hA _ _ _ (hpoint _ _ _) (h r hr s)
  | many w j k js =>
    obtain ⟨J,hJ,hj⟩ := j.uniform H hm
    obtain ⟨K,hK,hk⟩ := k.uniform H hm
    obtain ⟨D,hD,hd⟩ := root_tail_uniform H hm js
    obtain ⟨B,_,hB⟩ := w.torus M
    let C := (Fintype.card ι:ℝ)*J*K*D
    have hC : 0≤C := by dsimp [C]; positivity
    refine ⟨C*(Real.pi/m)*B,fun r hr s => ?_⟩
    apply ct_torus_integrate M w s (hB s).1 (hB s).2 hC (j.carrier.shift s).1 (k.carrier.shift s).1 _
      (hpoint _ _ _)
    intro x
    let V := w.value H.symbol s x.2
    let F := twoBandFrequencyBound m
    have hF (z) : 0 ≤ F z := by unfold F twoBandFrequencyBound; positivity
    have h₁ := (norm_mul_le _ _).trans (mul_le_mul (hj r hr s x) (hk r hr s x) (norm_nonneg _) (mul_nonneg hJ (hF _)))
    have h₂ := (norm_mul_le _ _).trans (mul_le_mul h₁ (hd r hr s x) (norm_nonneg _)
      (mul_nonneg (mul_nonneg hJ (hF _)) (mul_nonneg hK (hF _))))
    exact (graded_slot_trace_norm _).trans ((mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right h₂ (norm_nonneg V))) (Nat.cast_nonneg _)).trans_eq (by dsimp only [C,V,H,m,GradedMatterModel.rooted]; ring))

theorem ct_torus_loop_bounds (M : GradedMatterModel ι) {r : Q → ℝ}
    (hr : Measurable r) (hI : ∀ s, |r s| ≤ 1) {f}
    (hf : CTCombination (ctLoop M.rooted M.mass r) f) :
    Measurable (fun z : Q × GradedChargedLoop => f z.1 (M.chargedPoint z.2)) ∧
    ∃ B : ℝ, ∀ s, Integrable (fun x => f s (M.chargedPoint x)) gradedChargedMeasure ∧
      (∫ x, ‖f s (M.chargedPoint x)‖ ∂gradedChargedMeasure) ≤ B := by
  have he : Measurable (fun z : Q × GradedChargedLoop => (z.1,M.chargedPoint z.2)) :=
    measurable_fst.prodMk (M.measurable_chargedPoint.comp measurable_snd)
  refine ⟨(ct_loop_bounds M.mass_pos hr hI hf).1.comp he,?_⟩
  induction hf with
  | zero => exact ⟨0,fun s => by simp⟩
  | atom w =>
    obtain ⟨B,h⟩ := w.torus_uniform M
    simp only [ctLoop]
    exact ⟨B,fun s => h (r s) (hI s) s⟩
  | @add f g _ _ ha hb =>
    obtain ⟨A,hf⟩ := ha
    obtain ⟨B,hg⟩ := hb
    refine ⟨A+B,fun s => ⟨(hf s).1.add (hg s).1,?_⟩⟩
    apply (integral_mono ((hf s).1.add (hg s).1).norm
      ((hf s).1.norm.add (hg s).1.norm) (fun x => norm_add_le _ _)).trans
    simp only [Pi.add_apply]
    rw [integral_add (hf s).1.norm (hg s).1.norm]
    exact add_le_add (hf s).2 (hg s).2
  | @scale f u hu K hK _ ih =>
    obtain ⟨A,hf⟩ := ih
    refine ⟨K*A,fun s => ⟨(hf s).1.const_mul (u s),?_⟩⟩
    simp only [smul_eq_mul,norm_mul,integral_const_mul]
    exact mul_le_mul (hK s) (hf s).2 (integral_nonneg fun _ => norm_nonneg _)
      ((norm_nonneg _).trans (hK s))

end UV.SectorPlane
