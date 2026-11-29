import UV.ContinueWilsonVisitSharpSlice
import UV.ContinueOSResolvent
import Mathlib.Analysis.PSeries

/-! The original four-dimensional budget uses a coordinate unit as the
photon readout. Removing the component along the photon momentum gives
the full transverse projection on the fixed Euclidean carrier. -/

noncomputable section
open Real Finset
open scoped ENNReal RealInnerProductSpace
open UV.SectorPlane
namespace UV

def wilsonIntegerMomentum (p : Fin 4 → ℤ) : OSFourSpace :=
  WithLp.toLp 2 (fun j => (p j:ℝ))

theorem wilson_visit_axis_projector (j : Fin 4) (p : Fin 4 → ℤ) :
    wilsonTransverseEntry (osAxis j) (osAxis j) (wilsonIntegerMomentum p) =
      1 - (p j:ℝ)^2/‖wilsonIntegerMomentum p‖^2 := by
  simp only [wilsonTransverseEntry,Submodule.starProjection_orthogonal_val,Submodule.starProjection_singleton,
    inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,(osAxis j).property,one_pow]
  simp only [osAxis,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right,
    RCLike.conj_to_real,RCLike.ofReal_real_eq_id,id_eq,one_mul,wilsonIntegerMomentum,PiLp.toLp_apply]
  ring

private theorem inserted_norm (j : Fin 4) (m : ℤ) (k : OrderedHopWinding) :
    ‖wilsonIntegerMomentum (j.insertNth m k)‖^2 = (m:ℝ)^2 + ‖wilsonSliceMomentum k‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,wilsonIntegerMomentum,wilsonSliceMomentum,
    orderedTorusMomentum,PiLp.toLp_apply,one_mul]
  rw [Fin.sum_univ_succAbove _ j]
  simp

theorem wilson_visit_factor_antitone {L : ℝ} (hL : 0≤L) : Antitone (wilsonVisitFactor L) := by
  rcases hL.eq_or_lt with h|h
  · subst L; intro x y _; simp [wilsonVisitFactor]
  intro x y hxy
  simp only [wilsonVisitFactor,if_neg h.ne',wilson_visit_triangle h]
  apply intervalIntegral.integral_mono_on h.le
  · exact (by fun_prop : Continuous (fun t : ℝ => exp (-y*t)*(2/L)*(1-t/L))).intervalIntegrable _ _
  · exact (by fun_prop : Continuous (fun t : ℝ => exp (-x*t)*(2/L)*(1-t/L))).intervalIntegrable _ _
  intro t ht
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr ((div_le_one h).mpr ht.2))
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hxy) ht.1)

/-- One summand of B(D_L), with its Fourier zero mode removed. -/
def wilsonVisitAxisWeight (L : ℝ) (j : Fin 4) (p : Fin 4 → ℤ) : ℝ≥0∞ :=
  let q := wilsonIntegerMomentum p
  if p=0 then 0 else ENNReal.ofReal
    (wilsonTransverseEntry (osAxis j) (osAxis j) q *
      wilsonVisitFactor L (‖q‖^2) / (2*‖q‖^2) / (1+(p j:ℝ)^2))

def wilsonVisitBudget (L : ℝ) : ℝ≥0∞ := ∑ j : Fin 4, ∑' p, wilsonVisitAxisWeight L j p

private theorem inserted_zero (j : Fin 4) (m : ℤ) (k : OrderedHopWinding) :
    j.insertNth (α := fun _ => ℤ) m k = 0 ↔ m=0 ∧ k=0 := by
  constructor
  · intro h
    refine ⟨?_,funext fun i => ?_⟩
    · simpa only [Fin.insertNth_apply_same,Pi.zero_apply] using congrFun h j
    · simpa only [Fin.insertNth_apply_succAbove,Pi.zero_apply] using congrFun h (j.succAbove i)
  · rintro ⟨rfl,rfl⟩
    exact j.insertNth_self_removeNth (0:Fin 4 → ℤ)

theorem wilson_visit_perpendicular (L : ℝ) (j : Fin 4) (k : OrderedHopWinding) :
    wilsonVisitAxisWeight L j (j.insertNth (0:ℤ) k) = wilsonSliceWeight L k := by
  by_cases h : k=0
  · subst k
    rw [(inserted_zero j 0 0).mpr ⟨rfl,rfl⟩]
    simp [wilsonVisitAxisWeight,wilsonSliceWeight]
  · have h' : j.insertNth (α := fun _ => ℤ) (0:ℤ) k ≠ 0 := fun e => h ((inserted_zero _ _ _).mp e).2
    simp [wilsonVisitAxisWeight,wilsonSliceWeight,h,h',wilson_visit_axis_projector,inserted_norm]

theorem wilson_visit_axis_upper {L : ℝ} (hL : 0≤L) (j : Fin 4) (m : ℤ) (k : OrderedHopWinding) :
    wilsonVisitAxisWeight L j (j.insertNth m k) ≤
      ENNReal.ofReal (1/(1+(m:ℝ)^2)) * wilsonSliceWeight L k := by
  let z := ‖wilsonSliceMomentum k‖^2
  let y := (m:ℝ)^2 + z
  by_cases hk : k=0
  · subst k
    by_cases hm : m=0
    · subst m; rw [wilson_visit_perpendicular]; simp [wilsonSliceWeight]
    have hp : (m:ℝ)^2 ≠ 0 := pow_ne_zero _ (Int.cast_ne_zero.mpr hm)
    have hz0 : wilsonSliceMomentum 0 = 0 := by ext i; simp [wilsonSliceMomentum,orderedTorusMomentum]
    have hnon : j.insertNth (α := fun _ => ℤ) m (0 : OrderedHopWinding) ≠ 0 := fun e => hm ((inserted_zero _ _ _).mp e).1
    simp only [wilsonVisitAxisWeight,wilsonSliceWeight,if_neg hnon,if_true,wilson_visit_axis_projector,Fin.insertNth_apply_same,inserted_norm,hz0,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,div_self hp,sub_self,zero_mul,zero_div,ENNReal.ofReal_zero,mul_zero,le_refl]
  have hgap : 1 ≤ ‖wilsonSliceMomentum k‖ := ordered_torus_gap zero_lt_one (fun _ => le_rfl) hk
  have hz : 0<z := sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hgap)
  have hzy : z≤y := le_add_of_nonneg_left (sq_nonneg _)
  have hy := hz.trans_le hzy
  have hpos : 0 ≤ wilsonVisitFactor L y :=
    (div_nonneg (exp_pos _).le (by positivity)).trans (wilson_visit_factor_bounds hL hy.le).1
  have hproj : 1-(m:ℝ)^2/y ≤ 1 := sub_le_self _ (div_nonneg (sq_nonneg _) hy.le)
  have hm : 0 < 1+(m:ℝ)^2 := by positivity
  have h' : j.insertNth (α := fun _ => ℤ) m k ≠ 0 := fun h => hk ((inserted_zero _ _ _).mp h).2
  simp only [wilsonVisitAxisWeight,wilsonSliceWeight,if_neg h',if_neg hk,wilson_visit_axis_projector,
    Fin.insertNth_apply_same,inserted_norm,←ENNReal.ofReal_mul (by positivity : 0≤1/(1+(m:ℝ)^2))]
  apply ENNReal.ofReal_le_ofReal
  change (1-(m:ℝ)^2/y)*wilsonVisitFactor L y/(2*y)/(1+(m:ℝ)^2) ≤ 1/(1+(m:ℝ)^2)*(wilsonVisitFactor L z/(2*z))
  rw [one_div_mul_eq_div]
  apply div_le_div_of_nonneg_right _ hm.le
  apply le_trans (div_le_div_of_nonneg_right (mul_le_of_le_one_left hpos hproj) (by positivity))
  exact div_le_div₀ (hpos.trans (wilson_visit_factor_antitone hL hzy)) (wilson_visit_factor_antitone hL hzy) (by positivity) (mul_le_mul_of_nonneg_left hzy (by norm_num))

def wilsonAxisSum : ℝ := ∑' m : ℤ, 1/(1+(m:ℝ)^2)

theorem wilson_axis_sum_finite :
    (∑' m : ℤ, ENNReal.ofReal (1/(1+(m:ℝ)^2))) = ENNReal.ofReal wilsonAxisSum := by
  apply (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) _).symm
  apply ((Real.summable_one_div_int_pow (p := 2) |>.mpr (by decide)).add
    (hasSum_ite_eq (0:ℤ) (1:ℝ)).summable).of_nonneg_of_le (fun _ => by positivity)
  intro m
  by_cases hm : m=0
  · simp [hm]
  · simp only [if_neg hm,add_zero]
    exact one_div_le_one_div_of_le (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hm)) (le_add_of_nonneg_left zero_le_one)

theorem wilson_visit_budget_comparison {L : ℝ} (hL : 0≤L) :
    wilsonSliceBudget L ≤ wilsonVisitBudget L ∧
    wilsonVisitBudget L ≤ 4 * ENNReal.ofReal wilsonAxisSum * wilsonSliceBudget L := by
  have hs (j : Fin 4) : (∑' p, wilsonVisitAxisWeight L j p) =
      ∑' (m : ℤ) (k : OrderedHopWinding), wilsonVisitAxisWeight L j (j.insertNth m k) := by
    rw [← (Fin.insertNthEquiv (fun _ : Fin 4 => ℤ) j).tsum_eq,ENNReal.tsum_prod']
    rfl
  constructor
  · apply le_trans _ (single_le_sum (f := fun j => ∑' p, wilsonVisitAxisWeight L j p)
        (fun _ _ => zero_le _) (mem_univ (0:Fin 4)))
    change wilsonSliceBudget L ≤ ∑' p, wilsonVisitAxisWeight L 0 p
    rw [hs]
    apply le_trans _ (ENNReal.le_tsum (0:ℤ))
    simp only [wilson_visit_perpendicular,wilsonSliceBudget,le_refl]
  · unfold wilsonVisitBudget
    calc
      _ ≤ ∑ _ : Fin 4, (ENNReal.ofReal wilsonAxisSum * wilsonSliceBudget L) := by
        apply sum_le_sum
        intro j _
        rw [hs,←wilson_axis_sum_finite,←ENNReal.tsum_mul_right]
        apply ENNReal.tsum_le_tsum
        intro m
        rw [wilsonSliceBudget,←ENNReal.tsum_mul_left]
        exact ENNReal.tsum_le_tsum (wilson_visit_axis_upper hL j m)
      _ = _ := by simp [mul_assoc]

end UV
