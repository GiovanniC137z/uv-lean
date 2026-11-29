import UV.NormalWordDyadic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Compare the actual continuum integral over the contracted blocks with
the dyadic sum. A block coordinate here is the manuscript's 1 + y_B. -/

noncomputable section
open MeasureTheory Set Finset
open scoped Topology ENNReal
namespace UV.NormalWord

variable {B E : Type*} [Fintype B] [Fintype E]

def blockDensity (d : B → ℝ) (left right : E → B) (t : B → ℝ) : ℝ :=
  (∏ b, (t b)^(d b-1)) * ∏ e, min (t (left e)) (t (right e))

def dyadicCell (k : B → ℕ) : Set (B → ℝ) :=
  Set.pi Set.univ (fun b => Ico ((2:ℝ)^(k b)) ((2:ℝ)^(k b+1)))

private theorem density_nonneg (d : B → ℝ) (left right : E → B) {t : B → ℝ} (ht : ∀ b, 0 ≤ t b) :
    0 ≤ blockDensity d left right t :=
  mul_nonneg (prod_nonneg fun b _ => Real.rpow_nonneg (ht b) _)
    (prod_nonneg fun e _ => le_min (ht (left e)) (ht (right e)))

private theorem vertex_comparison {u x : ℝ} (hu : 0 < u) (hl : u ≤ x) (hh : x ≤ 2*u) (a : ℝ) :
    x^a ≤ (2:ℝ)^|a| *u^a ∧ u^a ≤ (2:ℝ)^|a| *x^a := by
  let y := x/u
  have hy : 1 ≤ y := (one_le_div hu).mpr hl
  have h₂ : y ≤ 2 := (div_le_iff₀ hu).mpr hh
  have hypos : 0 < y := zero_lt_one.trans_le hy
  have hyb (s : ℝ) : y^s ≤ (2:ℝ)^|s| :=
    (Real.rpow_le_rpow_of_exponent_le hy (le_abs_self s)).trans
      (Real.rpow_le_rpow hypos.le h₂ (abs_nonneg s))
  have he : x^a = y^a*u^a := by rw [←Real.mul_rpow hypos.le hu.le]; dsimp [y]; rw [div_mul_cancel₀ _ hu.ne']
  rw [he]
  refine ⟨mul_le_mul_of_nonneg_right (hyb a) (Real.rpow_nonneg hu.le a),?_⟩
  have hneg := hyb (-a)
  rw [abs_neg,Real.rpow_neg hypos.le,inv_eq_one_div,div_le_iff₀ (Real.rpow_pos_of_pos hypos a)] at hneg
  calc
    _ = 1*u^a := (one_mul _).symm
    _ ≤ ((2:ℝ)^|a| *y^a)*u^a := mul_le_mul_of_nonneg_right hneg (Real.rpow_nonneg hu.le a)
    _ = _ := mul_assoc _ _ _

private def cellConstant (d : B → ℝ) (E : Type*) [Fintype E] : ℝ :=
  (∏ b, (2:ℝ)^|d b-1|) * (2:ℝ)^(Fintype.card E)

private theorem density_comparison (d : B → ℝ) (left right : E → B) {u t : B → ℝ}
    (hu : ∀ b, 0 < u b) (h : ∀ b, u b ≤ t b ∧ t b ≤ 2*u b) :
    blockDensity d left right t ≤ cellConstant d E * blockDensity d left right u ∧
    blockDensity d left right u ≤ cellConstant d E * blockDensity d left right t := by
  classical
  have ht (b : B) := (hu b).trans_le (h b).1
  have hv (b : B) := vertex_comparison (hu b) (h b).1 (h b).2 (d b-1)
  have he (e : E) : min (t (left e)) (t (right e)) ≤ 2 * min (u (left e)) (u (right e)) ∧
      min (u (left e)) (u (right e)) ≤ 2 * min (t (left e)) (t (right e)) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact ⟨min_le_min (h _).2 (h _).2,min_le_min (by linarith [(h (left e)).1, ht (left e)])
      (by linarith [(h (right e)).1, ht (right e)])⟩
  have helper (x y : B → ℝ) (hx : ∀ b, 0 < x b)
      (hv' : ∀ b, (x b)^(d b-1) ≤ (2:ℝ)^|d b-1| *(y b)^(d b-1))
      (he' : ∀ e, min (x (left e)) (x (right e)) ≤ 2*min (y (left e)) (y (right e))) :
      blockDensity d left right x ≤ cellConstant d E * blockDensity d left right y := by
    have V := Finset.prod_le_prod (s := univ) (fun b _ => Real.rpow_nonneg (hx b).le (d b-1)) (fun b _ => hv' b)
    have N := Finset.prod_le_prod (s := univ) (fun e _ => le_min (hx (left e)).le (hx (right e)).le) (fun e _ => he' e)
    have H := mul_le_mul V N (prod_nonneg fun e _ => le_min (hx (left e)).le (hx (right e)).le)
      ((prod_nonneg fun b _ => Real.rpow_nonneg (hx b).le (d b-1)).trans V)
    simp only [prod_mul_distrib,Finset.prod_const,card_univ] at H
    unfold blockDensity cellConstant
    convert H using 1; ring
  exact ⟨helper t u ht (fun b => (hv b).1) (fun e => (he e).1),helper u t hu (fun b => (hv b).2) (fun e => (he e).2)⟩

private theorem cell_volume (k : B → ℕ) :
    volume.real (dyadicCell k) = ∏ b, (2:ℝ)^k b := by
  have hn (b : B) : (2:ℝ)^(k b+1) - 2^k b = 2^k b := by rw [pow_succ]; ring
  unfold dyadicCell Measure.real
  rw [Real.volume_pi_Ico_toReal]
  · simp only [hn]
  · intro b
    dsimp only
    rw [pow_succ]
    linarith [pow_pos (by norm_num : (0:ℝ) < 2) (k b)]

theorem cell_weight (d : B → ℝ) (left right : E → B) (k : B → ℕ) :
    volume.real (dyadicCell k) * blockDensity d left right (fun b => (2:ℝ)^k b) =
      (2:ℝ)^boxExponent d left right k := by
  rw [cell_volume,blockDensity,boxExponent,Real.rpow_add (by norm_num)]
  rw [Real.rpow_sum_of_pos (by norm_num),Real.rpow_sum_of_pos (by norm_num)]
  rw [←mul_assoc,←prod_mul_distrib]
  apply congrArg₂ (· * ·)
  · apply prod_congr rfl
    intro b _
    rw [←Real.rpow_natCast (2:ℝ) (k b),←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),←Real.rpow_add (by norm_num)]
    congr 1
    ring
  · apply prod_congr rfl
    intro e _
    rw [Real.rpow_natCast]
    rcases le_total (k (left e)) (k (right e)) with h | h
    · rw [min_eq_left h,min_eq_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h)]
    · rw [min_eq_right h,min_eq_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h)]

omit [Fintype B] in
private theorem cells_cover :
    (⋃ k : B → ℕ, dyadicCell k) = Set.pi Set.univ (fun _ : B => Ici (1:ℝ)) := by
  ext t
  constructor
  · intro ht
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp ht
    intro b _
    exact (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans (hk b (Set.mem_univ _)).1
  · intro ht
    choose k hk using fun b => exists_nat_pow_near (ht b (Set.mem_univ _)) (by norm_num : (1:ℝ) < 2)
    exact Set.mem_iUnion.mpr ⟨k,fun b _ => hk b⟩

omit [Fintype B] in
private theorem cells_disjoint : Pairwise (Function.onFun Disjoint (dyadicCell (B := B))) := by
  intro k j hkj
  obtain ⟨b,hb⟩ : ∃ b, k b ≠ j b := Function.ne_iff.mp hkj
  apply Set.disjoint_left.mpr
  intro t ht ht'
  have h := ht b (Set.mem_univ _)
  have h' := ht' b (Set.mem_univ _)
  rcases Nat.lt_or_gt_of_ne hb with hl | hl
  · exact (not_lt_of_ge (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_le_of_lt hl))) (h'.1.trans_lt h.2)
  · exact (not_lt_of_ge (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_le_of_lt hl))) (h.1.trans_lt h'.2)

/-- Absolute integrability of the reduced continuum integral is equivalent
to every strict subset inequality of the exceptional angular mode. -/
theorem block_integral_iff [DecidableEq B] (d : B → ℝ) (left right : E → B) :
    IntegrableOn (blockDensity d left right) (Set.pi Set.univ (fun _ : B => Ici (1:ℝ))) ↔
      ∀ S : Finset B, S.Nonempty → cutExponent d left right S < 0 := by
  classical
  let F := blockDensity d left right
  let C := cellConstant d E
  let W := fun k : B → ℕ => (2:ℝ)^boxExponent d left right k
  let D := fun k : B → ℕ => ∫ t in dyadicCell k, ‖F t‖
  have hm (k : B → ℕ) : MeasurableSet (dyadicCell k) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  have hfin (k : B → ℕ) : volume (dyadicCell k) ≠ ⊤ := by
    rw [dyadicCell,Real.volume_pi_Ico]
    exact ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)
  have hF : Measurable F := by
    change Measurable (fun t : B → ℝ => (∏ b, (t b)^(d b-1)) * ∏ e, min (t (left e)) (t (right e)))
    fun_prop
  have point (k : B → ℕ) (t : B → ℝ) (ht : t ∈ dyadicCell k) :
      ‖F t‖ ≤ C * F (fun b => (2:ℝ)^k b) ∧ F (fun b => (2:ℝ)^k b) ≤ C * ‖F t‖ := by
    have hh (b : B) : (2:ℝ)^k b ≤ t b ∧ t b ≤ 2 * 2^k b := by
      have h := ht b (Set.mem_univ _)
      exact ⟨h.1, (by simpa only [pow_succ,mul_comm (2:ℝ)] using h.2.le)⟩
    have nn := density_nonneg d left right (fun b => (pow_pos (by norm_num : (0:ℝ) < 2) (k b)).le.trans (hh b).1)
    rw [Real.norm_of_nonneg nn]
    exact density_comparison d left right (fun b => by positivity) hh
  have hi (k : B → ℕ) : IntegrableOn F (dyadicCell k) := by
    apply (integrableOn_const (C := C * F (fun b => (2:ℝ)^k b)) (hfin k)).mono' hF.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (hm k)] with t ht
    exact (point k t ht).1
  have bounds (k : B → ℕ) : D k ≤ C * W k ∧ W k ≤ C * D k := by
    let t₀ := fun b => (2:ℝ)^k b
    have hu := setIntegral_mono_on (hi k).norm (integrableOn_const (C := C*F t₀) (hfin k))
      (hm k) (fun t ht => (point k t ht).1)
    have hl := setIntegral_mono_on (integrableOn_const (C := F t₀) (hfin k)) ((hi k).norm.const_mul C)
      (hm k) (fun t ht => (point k t ht).2)
    rw [setIntegral_const,smul_eq_mul] at hu hl
    rw [integral_const_mul] at hl
    have hw : volume.real (dyadicCell k)*F t₀ = W k := cell_weight d left right k
    rw [←hw]
    exact ⟨by simpa only [mul_left_comm (volume.real (dyadicCell k)) C] using hu,hl⟩
  rw [←box_summable_iff,←cells_cover]
  constructor
  · intro hk
    have H := (hasSum_integral_iUnion hm cells_disjoint hk.norm).summable
    exact Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (by norm_num) _) (fun k => (bounds k).2)
      (H.mul_left C)
  · intro hs
    exact integrableOn_iUnion_of_summable_integral_norm hi (Summable.of_nonneg_of_le
      (fun _ => integral_nonneg (fun _ => norm_nonneg _)) (fun k => (bounds k).1) (hs.mul_left C))

end UV.NormalWord
