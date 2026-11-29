import UV.ContinueTwoBandGradedGaugeMode
import UV.ContinueOrderedTorusTree
import UV.ContinueOrderedEnvelopeSewing

/-! A Coulomb chord retains its two individually chosen gauge-completed
ends, and a transverse chord retains its projected spatial components.
Both endpoints use the same exponential readout. -/

noncomputable section
open MeasureTheory Real
namespace UV.SectorPlane

inductive GradedScalarEnd where
  | low
  | longitudinal
  | endpoint

def GradedScalarEnd.factor {v : ℝ} (e : GradedScalarEnd) (c : GradedGaugeCutoff v) (p ν : ℝ) : ℝ :=
  match e with
  | .low => 1-c.theta ν
  | .longitudinal => p*(c.theta ν/ν)
  | .endpoint => c.theta ν/ν

theorem GradedScalarEnd.factor_bound {v : ℝ} (e : GradedScalarEnd) (c : GradedGaugeCutoff v)
    {p : ℝ} (hp : 0≤p) (ν : ℝ) : |e.factor c p ν| ≤ c.scalarEnd p ν := by
  have hh := sub_nonneg.mpr (c.range ν).2
  have ht := abs_nonneg (c.theta ν/ν)
  cases e with
  | low => rw [factor,abs_of_nonneg hh,GradedGaugeCutoff.scalarEnd]; nlinarith
  | longitudinal => rw [factor,abs_mul,abs_of_nonneg hp,GradedGaugeCutoff.scalarEnd]; nlinarith
  | endpoint => unfold factor GradedGaugeCutoff.scalarEnd; nlinarith [mul_nonneg hp ht]

private theorem graded_end_even {v : ℝ} (c : GradedGaugeCutoff v) (p ν : ℝ) : c.scalarEnd p (-ν)=c.scalarEnd p ν := by
  simp [GradedGaugeCutoff.scalarEnd,c.even,div_neg]

inductive GradedPhotonLine where
  | transverse (i j : Fin 3)
  | coulomb (first second : GradedScalarEnd)

def GradedPhotonLine.kind : GradedPhotonLine → OrderedPhotonKind
  | .transverse .. => .transverse
  | .coulomb .. => .coulomb

def GradedPhotonLine.value {v : ℝ} (e : GradedPhotonLine) (c : GradedGaugeCutoff v) (δ : Fin 3 → ℝ)
    (a : ℝ) (x : OrderedTorusTransfer) : ℝ :=
  let p := orderedTorusMomentum δ x.1
  match e with
  | .transverse i j => orderedSpatialProjector i j p * orderedTorusTransverse δ a x.1 x.2
  | .coulomb l r => if x.1=0 then 0 else
      (exp (-(a*‖p‖))*l.factor c ‖p‖ x.2)*(exp (-(a*‖p‖))*r.factor c ‖p‖ (-x.2))/‖p‖^2

theorem GradedPhotonLine.measurable {v : ℝ} (e : GradedPhotonLine) (c : GradedGaugeCutoff v) (δ : Fin 3 → ℝ) (a : ℝ) :
    Measurable (e.value c δ a) := by
  let p := fun x : OrderedTorusTransfer => orderedTorusMomentum δ x.1
  have hp : Measurable p := (measurable_of_countable (orderedTorusMomentum δ)).comp measurable_fst
  have hθ := c.smooth.continuous.measurable
  cases e with
  | transverse i j => exact ((measurable_orderedSpatialProjector i j).comp hp).mul (OrderedPhotonKind.transverse.torusLine_measurable δ a)
  | coulomb l r =>
    have he (L : GradedScalarEnd) {g : OrderedTorusTransfer → ℝ} (hg : Measurable g) :
        Measurable (fun x => L.factor c ‖p x‖ (g x)) := by
      cases L with
      | low => exact measurable_const.sub (hθ.comp hg)
      | longitudinal => exact hp.norm.mul ((hθ.comp hg).div hg)
      | endpoint => exact (hθ.comp hg).div hg
    have hw : Measurable (fun x => exp (-(a*‖p x‖))) := Real.continuous_exp.measurable.comp ((measurable_const.mul hp.norm).neg)
    exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const
      (((hw.mul (he l measurable_snd)).mul (hw.mul (he r measurable_snd.neg))).div (hp.norm.pow_const 2))

theorem GradedPhotonLine.domination {v a : ℝ} (e : GradedPhotonLine) (c : GradedGaugeCutoff v)
    (hv : 0<v) (ha : 0<a) (δ : Fin 3 → ℝ) (x : OrderedTorusTransfer) :
    |e.value c δ a x| ≤ max 1 ((((1+2*v)+(1+v⁻¹))*(1+(a/2)⁻¹))^2) * e.kind.torusLine δ (a/2) x := by
  let K := (((1+2*v)+(1+v⁻¹))*(1+(a/2)⁻¹))^2
  let p := ‖orderedTorusMomentum δ x.1‖
  have hp : 0≤p := norm_nonneg _
  cases e with
  | transverse i j =>
    have hT := OrderedPhotonKind.transverse.torusLine_nonneg δ a x
    change 0≤orderedTorusTransverse δ a x.1 x.2 at hT
    rw [value,abs_mul,abs_of_nonneg hT]
    apply (mul_le_of_le_one_left hT (ordered_spatial_projector_bound _ _ _)).trans
    have he : orderedTorusTransverse δ a x.1 x.2 ≤ orderedTorusTransverse δ (a/2) x.1 x.2 := by
      unfold orderedTorusTransverse
      split_ifs
      · rfl
      · apply div_le_div_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity)
        change -(2*a*p) ≤ -(2*(a/2)*p)
        nlinarith [mul_nonneg ha.le hp]
    exact he.trans (le_mul_of_one_le_left (OrderedPhotonKind.transverse.torusLine_nonneg _ _ _) (le_max_left 1 K))
  | coulomb l r =>
    have h := c.coulomb_domination hv (half_pos ha) (show 2*(a/2)≤a by linarith) δ x.1 x.2
    apply LE.le.trans (b := c.coulomb δ a x.1 x.2) _ (h.trans (mul_le_mul_of_nonneg_right (le_max_right 1 K)
      (OrderedPhotonKind.coulomb.torusLine_nonneg _ _ x)))
    by_cases hx : x.1=0
    · simp [value,GradedGaugeCutoff.coulomb,hx]
    rw [value,if_neg hx,GradedGaugeCutoff.coulomb,if_neg hx,abs_div,abs_of_nonneg (sq_nonneg ‖orderedTorusMomentum δ x.1‖),sq]
    simp only [abs_mul,abs_of_nonneg (exp_nonneg _)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h₁ := l.factor_bound c hp x.2
    have h₂ := r.factor_bound c hp (-x.2)
    rw [graded_end_even] at h₂
    let w := exp (-(a*p))
    have hw : 0≤w := exp_nonneg _
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left h₁ hw) (mul_le_mul_of_nonneg_left h₂ hw)
      (mul_nonneg hw (abs_nonneg _)) (mul_nonneg hw ((abs_nonneg _).trans h₁))
    simpa only [sq] using hh

end UV.SectorPlane
