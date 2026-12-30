import UV.ContinueWilsonVisitContact
import UV.ContinueWilsonVisitSharpSlice

/-! Exact summand for the positive mixed curvature on the perpendicular
slice, with its three-dimensional cutoff in the Euclidean norm. -/
noncomputable section
open Real Finset UV.SectorPlane
open scoped ENNReal
namespace UV.LinkCurvature
open private UV.inserted_norm from UV.ContinueWilsonVisitTorus

def point (j : Fin 4) (k : OrderedHopWinding) : Fin 4 → ℤ := j.insertNth (0:ℤ) k
def item (L h R : ℝ) (j : Fin 4) (k : OrderedHopWinding) :=
  let r := ‖wilsonIntegerMomentum (point j k)‖
  if r≤R then ENNReal.ofReal (r^2) * wilsonContactLine L j (point j k) h else 0
def cost (L h R : ℝ) (j : Fin 4) := ∑' k, item L h R j k

theorem parameterization (j : Fin 4) :
    Function.Injective (point j) ∧ Set.range (point j) = {p | p j = 0} := by
  constructor
  · intro k l e
    ext a
    simpa [point] using congrFun e (j.succAbove a)
  ext p
  constructor
  · rintro ⟨k,rfl⟩
    simp [point]
  intro h
  exact ⟨j.removeNth p, by unfold point;rw [←(show p j = 0 from h),j.insertNth_self_removeNth]⟩

theorem point_norm (j : Fin 4) (k : OrderedHopWinding) :
    ‖wilsonIntegerMomentum (point j k)‖ = ‖wilsonSliceMomentum k‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [point,UV.inserted_norm,Int.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_add]

theorem item_zero (L h R : ℝ) (j : Fin 4) : item L h R j 0 = 0 := by
  simp only [item,point,wilson_contact_line_perpendicular]
  simp [wilsonSliceWeight]

theorem item_eq {L R : ℝ} (hL : 0<L) (h : ℝ) (j : Fin 4) {k : OrderedHopWinding}
    (hk : k ≠ 0) (hr : ‖wilsonSliceMomentum k‖ ≤ R) :
    item L h R j k =
      ENNReal.ofReal (h^2 * wilsonVisitMultiplier L (‖wilsonSliceMomentum k‖^2) / 2) := by
  have hgap : 1 ≤ ‖wilsonSliceMomentum k‖ := ordered_torus_gap zero_lt_one (fun _ => le_rfl) hk
  have hp := zero_lt_one.trans_le hgap
  rw [item,point_norm,if_pos hr,point,wilson_contact_line_perpendicular,
    wilsonSliceWeight,if_neg hk,wilsonVisitFactor,if_neg hL.ne',
    ←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  field_simp

theorem slice_shell {L h R : ℝ} (hL : 0<L) (hh : h ∈ Set.Icc (1:ℝ) 2)
    (j : Fin 4) (n : ℕ) (k : OrderedHopWinding) (hk : (n:ℝ)+1 ≤ ‖wilsonSliceMomentum k‖) :
    item L h R j k ≤ if (n:ℝ)+1 ≤ R then ENNReal.ofReal (6/(L*((n:ℝ)+1)^2)) else 0 := by
  by_cases hz : k=0
  · subst k;rw [item_zero];exact zero_le _
  by_cases hr : ‖wilsonSliceMomentum k‖ ≤ R
  · have hmul := (wilson_visit_reciprocal_bounds hL (sq_nonneg ‖wilsonSliceMomentum k‖)).2
    rw [if_pos (hk.trans hr),item_eq hL h j hz hr]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 2^2*(3/(L*((n:ℝ)+1)^2))/2 := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (zero_le_one.trans hh.1) hh.2 2) (by positivity : (0:ℝ)≤3/(L*((n:ℝ)+1)^2))
          |>.trans' (mul_le_mul_of_nonneg_left (hmul.trans ?_) (sq_nonneg _))) (by norm_num)
        gcongr
        refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
        gcongr
      _ = _ := by ring
  simp only [item,point_norm,if_neg hr]
  exact zero_le _

end UV.LinkCurvature
