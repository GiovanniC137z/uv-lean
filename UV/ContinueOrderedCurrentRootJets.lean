import UV.ContinueOrderedCurrentRootResolvent

/-! Each actual mixed directional derivative of the graded charged inverse
is its finite product-rule word. Positive orders retain two massive
frequency factors in addition to uniformity over the spatial continuum. -/

noncomputable section

open MeasureTheory Complex Matrix
open scoped SchwartzMap Matrix.Norms.L2Operator

namespace UV.SectorPlane

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rootedDirectional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    List RootMomentum → (RootMomentum → E) → RootMomentum → E
  | [], f, x => f x
  | v::vs, f, x => deriv (fun t : ℝ => rootedDirectional vs f (x+t • v)) 0

def RootedInverseWord.jet (H : RootedHopping ι) : List RootMomentum → RootedInverseWord ι
  | [] => .inverse
  | v::vs => (jet H vs).diff H v

theorem RootedHopping.actual_jet (H : RootedHopping ι) {m : ℝ} (hm : 0<m) (r : ℝ)
    (vs : List RootMomentum) (x : RootMomentum) :
    rootedDirectional vs (H.inverse m r) x = (RootedInverseWord.jet H vs).eval H m r x := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    simp only [rootedDirectional,ih,RootedInverseWord.jet]
    simpa only [zero_smul,add_zero] using ((RootedInverseWord.jet H vs).derivative H hm r x v 0).deriv

theorem RootedHopping.ordered_jet_bound (H : RootedHopping ι) {m : ℝ} (hm : 0<m) (vs : List RootMomentum) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, |r| ≤ 1 → ∀ x : RootMomentum,
      ‖rootedDirectional vs (H.inverse m r) x‖ ≤ C*twoBandFrequencyBound m x.1 := by
  simpa only [H.actual_jet hm] using (RootedInverseWord.jet H vs).bound H hm

/-- Every differentiated term contains two massive resolvents. This is
especially useful for a trace with only one original charged propagator. -/
theorem RootedInverseWord.diff_bound (W : RootedInverseWord ι) (H : RootedHopping ι) {m : ℝ} (hm : 0<m) (v : RootMomentum) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, |r| ≤ 1 → ∀ x : RootMomentum,
      ‖(W.diff H v).eval H m r x‖ ≤ C*(twoBandFrequencyBound m x.1)^2 := by
  have hs (f : RootedInverseWord ι) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r, |r| ≤ 1 → ∀ x : RootMomentum,
      ‖f.eval H m r x‖ ≤ C*twoBandFrequencyBound m x.1 := f.bound H hm
  have hi (l r : RootedInverseWord ι) (b : RootedInsertion ι) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |s| ≤ 1 → ∀ x : RootMomentum,
      ‖(RootedInverseWord.insert l b r).eval H m s x‖ ≤ C*(twoBandFrequencyBound m x.1)^2 := by
    obtain ⟨A,hA,hl⟩ := hs l
    obtain ⟨B,hB,hr⟩ := hs r
    let M := ‖b.constant‖ + SchwartzMap.seminorm ℝ 0 0 b.spatial
    have hM : 0 ≤ M := add_nonneg (norm_nonneg _) (apply_nonneg _ _)
    refine ⟨A*M*B,by positivity,fun s h x => ?_⟩
    have hF : 0 ≤ twoBandFrequencyBound m x.1 := by unfold twoBandFrequencyBound; positivity
    exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans
      ((mul_le_mul (mul_le_mul (hl s h x) (b.uniform h x) (norm_nonneg _) (by positivity))
        (hr s h x) (norm_nonneg _) (by positivity)).trans_eq (by ring))
  let Good := fun W : RootedInverseWord ι => ∃ C : ℝ, 0 ≤ C ∧ ∀ r, |r| ≤ 1 → ∀ x : RootMomentum,
      ‖W.eval H m r x‖ ≤ C*(twoBandFrequencyBound m x.1)^2
  have hadd {f g : RootedInverseWord ι} (hf : Good f) (hg : Good g) : Good (.sum f g) := by
    obtain ⟨A,hA,hf⟩ := hf
    obtain ⟨B,hB,hg⟩ := hg
    exact ⟨A+B,add_nonneg hA hB,fun r h x => (norm_add_le _ _).trans
      ((add_le_add (hf r h x) (hg r h x)).trans_eq (add_mul A B _).symm)⟩
  induction W with
  | inverse => exact hi _ _ _
  | sum f g hf hg => exact hadd hf hg
  | insert f b g _ _ => exact hadd (hadd (hi _ _ _) (hi _ _ _)) (hi _ _ _)

theorem RootedHopping.positive_jet_bound (H : RootedHopping ι) {m : ℝ} (hm : 0<m) (v : RootMomentum) (vs : List RootMomentum) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, |r| ≤ 1 → ∀ x : RootMomentum,
      ‖rootedDirectional (v::vs) (H.inverse m r) x‖ ≤ C*(twoBandFrequencyBound m x.1)^2 := by
  simpa only [H.actual_jet hm,RootedInverseWord.jet] using (RootedInverseWord.jet H vs).diff_bound H hm v

theorem RootedHopping.inverse_continuous (H : RootedHopping ι) {m : ℝ} (hm : 0<m) :
    Continuous (fun z : ℝ × RootMomentum => H.inverse m z.1 z.2) := by
  let D := fun z : ℝ × RootMomentum => ((H.data z.2.2).scale z.1).symbol m z.2.1
  have he : (fun z : ℝ × RootMomentum => H.inverse m z.1 z.2) = Ring.inverse ∘ D :=
    funext fun _ => Matrix.nonsing_inv_eq_ringInverse _
  have hD : Continuous D := by
    simp only [D,GradedHopping.symbol,GradedHopping.hamiltonian,GradedHopping.scale,H.grading,H.hopping]
    have h := H.symbol.continuous
    fun_prop
  rw [he,continuous_iff_continuousAt]
  intro z
  have hlocal : ContinuousAt Ring.inverse (D z) :=
    (differentiableAt_inverse (𝕜 := ℝ) (((H.data z.2.2).scale z.1).symbol_unit hm z.2.1)).continuousAt
  exact hlocal.comp hD.continuousAt

theorem RootedInverseWord.eval_continuous (W : RootedInverseWord ι) (H : RootedHopping ι) {m : ℝ} (hm : 0<m) :
    Continuous (fun z : ℝ × RootMomentum => W.eval H m z.1 z.2) := by
  induction W with
  | inverse => exact H.inverse_continuous hm
  | sum f g hf hg => exact hf.add hg
  | insert f b g hf hg =>
    have hb : Continuous (fun z : ℝ × RootMomentum => b.eval z.1 z.2) := by
      unfold RootedInsertion.eval
      have h := b.spatial.continuous
      fun_prop
    exact (hf.matrix_mul hb).matrix_mul hg

theorem RootedHopping.jet_continuous (H : RootedHopping ι) {m : ℝ} (hm : 0<m) (vs : List RootMomentum) :
    Continuous (fun z : ℝ × RootMomentum => rootedDirectional vs (H.inverse m z.1) z.2) := by
  simpa only [H.actual_jet hm] using (RootedInverseWord.jet H vs).eval_continuous H hm

end UV.SectorPlane
