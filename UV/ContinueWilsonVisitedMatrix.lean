import UV.ContinueWilsonChargedGraph
import UV.ContinueWilsonVisitBudgetLaw

/-! The visited covariance is a positive complex matrix on the four unit
readouts. Its diagonal budget is the same four-dimensional sum used
in the sharp shared-depth theorem. -/

noncomputable section
open Finset Real MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Matrix ComplexOrder
open UV.FurtherCurvatureShell (TorusMode)
namespace UV

def wilsonVisitedMatrix (L : ℝ) (p : TorusMode) : Matrix (Fin 4) (Fin 4) ℂ :=
  let q := wilsonIntegerMomentum p
  fun i j => (wilsonTransverseEntry (osAxis i) (osAxis j) q *
    wilsonVisitFactor L (‖q‖^2)/(2*‖q‖^2) : ℝ)

/-- Explicit real transverse square root on the named four unit directions. -/
def wilsonVisitRoot (L : ℝ) (p : TorusMode) : Matrix (Fin 4) (Fin 4) ℂ :=
  let q := wilsonIntegerMomentum p
  let d := wilsonVisitFactor L (‖q‖^2)/(2*‖q‖^2)
  fun k i => (√d*((ℝ ∙ q)ᗮ.starProjection (osAxis i).val) k : ℝ)

theorem wilson_visit_root_gram {L : ℝ} (hL : 0≤L) (p : TorusMode) :
    wilsonVisitedMatrix L p = (wilsonVisitRoot L p)ᴴ * wilsonVisitRoot L p := by
  let q := wilsonIntegerMomentum p
  let S := (ℝ ∙ q)ᗮ
  let V := fun i => S.starProjection (osAxis i).val
  let d := wilsonVisitFactor L (‖q‖^2)/(2*‖q‖^2)
  have hd : 0≤d := by
    apply div_nonneg _ (by positivity)
    exact (le_of_lt (by positivity : 0 < exp (-2)/(1+L*‖q‖^2))).trans
      (wilson_visit_factor_bounds hL (sq_nonneg _)).1
  let A : Matrix (Fin 4) (Fin 4) ℂ := fun k i => (√d*(V i) k:ℝ)
  have he (i j : Fin 4) : wilsonTransverseEntry (osAxis i) (osAxis j) q = ⟪V i,V j⟫ := by
    rw [show ⟪V i,V j⟫ = ⟪(osAxis i).val, S.starProjection (V j)⟫ from S.inner_starProjection_left_eq_right _ _]
    rw [S.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem _)]
    rfl
  have eqM : wilsonVisitedMatrix L p = Aᴴ*A := by
    ext i j : 1
    change ((wilsonTransverseEntry (osAxis i) (osAxis j) q * wilsonVisitFactor L (‖q‖^2)/(2*‖q‖^2):ℝ):ℂ) = _
    rw [show wilsonTransverseEntry (osAxis i) (osAxis j) q * wilsonVisitFactor L (‖q‖^2)/(2*‖q‖^2)
      = d * wilsonTransverseEntry (osAxis i) (osAxis j) q by dsimp [d]; ring,he,PiLp.inner_apply,
      Matrix.mul_apply]
    simp only [RCLike.inner_apply,conj_trivial,Finset.mul_sum,Complex.ofReal_sum,Matrix.conjTranspose_apply,A,
      Complex.star_def,Complex.conj_ofReal]
    apply sum_congr rfl
    intro k _
    push_cast
    have hr := congrArg Complex.ofReal (Real.sq_sqrt hd)
    push_cast at hr
    linear_combination -((V i k:ℂ)*(V j k:ℂ))*hr
  exact eqM

theorem wilson_visited_matrix_positive {L : ℝ} (hL : 0≤L) (p : TorusMode) :
    (wilsonVisitedMatrix L p).PosSemidef := by
  rw [wilson_visit_root_gram hL]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem wilson_visited_matrix_budget (L : ℝ) :
    wilsonPhotonBudget (wilsonVisitedMatrix L) = wilsonVisitBudget L := by
  have he (p : TorusMode) (j : Fin 4) :
      wilsonPhotonAxisWeight (wilsonVisitedMatrix L) p j = wilsonVisitAxisWeight L j p := by
    simp only [wilsonPhotonAxisWeight,wilsonVisitAxisWeight,wilsonVisitedMatrix,Complex.ofReal_re]
  unfold wilsonPhotonBudget wilsonVisitBudget
  simp_rw [he]
  simpa only [tsum_fintype] using (ENNReal.tsum_comm (f:=fun p j => wilsonVisitAxisWeight L j p))

/-- A joint graph estimate with constants uniform in the common depth
integrates against the derived diffusion law at every finite order. -/
theorem wilson_derived_graph_depth {d : ℝ} (hd : 0<d) (n : ℕ) (G : ℝ → ℝ≥0∞)
    {C : ℝ≥0∞} (hC : C<∞) (hG : ∀ L,0<L → G L ≤ C * (8*wilsonPhotonBudget (wilsonVisitedMatrix L))^n) :
    (∫⁻ L in Ioi (0:ℝ), G L ∂wilsonNormalReturnMeasure d) < ∞ := by
  apply lt_of_le_of_lt (b := (C*8^n)*(∫⁻ L in Ioi (0:ℝ), (wilsonVisitBudget L)^n ∂wilsonNormalReturnMeasure d))
  · rw [←lintegral_const_mul' _ _ (ENNReal.mul_lt_top hC (by finiteness)).ne]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    simpa only [wilson_visited_matrix_budget,mul_pow,mul_assoc] using hG L hL
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hC (by finiteness)) ((lintegral_mono_set (μ:=wilsonNormalReturnMeasure d) (f:=fun L => (wilsonVisitBudget L)^n) Set.Ioi_subset_Ici_self).trans_lt (wilson_prepared_budget_finite hd n))

end UV
