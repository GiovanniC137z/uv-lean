import UV.LocalFinishRing
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! A varying positive overlap on the physical transverse port.
The monotone weight is evaluated at the largest dilation only on the
lower side of the difference estimate. -/
noncomputable section
namespace UV.LocalLaws
open MeasureTheory Set Filter UV.ContinuationSewing UV.RevisionSpectrum
open scoped ENNReal
open private UV.LocalLaws.diff_cost from UV.LocalFinishRing

def weighted (z F : ℝ → ℝ) (x : ℝ) := z x ^ 2 * ringCost F x

variable {R : ℝ} {z F : ℝ → ℝ}

private theorem compare (hz : AntitoneOn z (Ici R)) (hp : ∀ x ≥ R, 0 ≤ z x)
    {x : ℝ} (hx : R ≤ x) (hx' : 0 < x) {k : ℝ} (hk : 1 ≤ k)
    {B : ℝ} (N : ℕ) (hB : k + N ≤ B) :
    z (B*x)^2 * shellSum (ringCost F) x N k ≤ shellSum (weighted z F) x N k := by
  induction N generalizing k with
  | zero =>
    simp only [Nat.cast_zero,add_zero] at hB
    have h := mul_le_mul_of_nonneg_right hB hx'.le
    have ht := hx.trans (le_mul_of_one_le_left hx'.le hk)
    rw [shellSum,shellSum,weighted,abs_mul,abs_of_nonneg (sq_nonneg (z (k*x)))]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hp _ (ht.trans h)) (hz ht (ht.trans h) h) 2) (abs_nonneg _)
  | succ n ih =>
    rw [shellSum,shellSum,mul_add]
    push_cast at hB
    exact add_le_add (ih hk (by linarith)) (ih (k:=k+1) (by linarith) (by linarith))

private theorem shell_int (hr : 0<R) (K : ℝ → ℝ) (hi : IntegrableOn K (Ioi R))
    (n : ℕ) (k : ℝ) (hk : 1 ≤ k) : IntegrableOn (fun x => shellSum K x n k) (Ioi R) := by
  induction n generalizing k with
  | zero =>
    simp only [shellSum]
    exact ((integrableOn_Ioi_comp_mul_left_iff K R (by linarith : 0<k)).mpr
      (hi.mono_set (Ioi_subset_Ioi (le_mul_of_one_le_left hr.le hk)))).abs
  | succ n ih =>
    simp only [shellSum]
    exact (ih k hk).add (ih (k+1) (by linarith))

theorem weighted_difference (hr : 0<R) (hz : AntitoneOn z (Ici R)) (hp : ∀ x ≥ R, 0 ≤ z x)
    (N : ℕ) {c : ℝ} (hc : 0<c)
    (hl : ∀ x ≥ R, c/x ≤ |reciprocalDiff x N F x|)
    (hi : IntegrableOn (weighted z F) (Ioi R)) :
    IntegrableOn (fun x => z x ^ 2 / x) (Ioi R) := by
  let B := 1+(N:ℝ)
  have hb : 1 ≤ B := by unfold B; simp
  have bp : 0 < B := lt_of_lt_of_le zero_lt_one hb
  have top : R ≤ B*R := le_mul_of_one_le_left hr.le hb
  have mz : Measurable (fun x => z (max R x)) :=
    Antitone.measurable fun x y hab => hz (mem_Ici.mpr (le_max_left R x)) (mem_Ici.mpr (le_max_left R y)) (max_le_max le_rfl hab)

  have htail : IntegrableOn (fun x => z x ^ 2 / x) (Ioi (B*R)) := by
    rw [←integrableOn_Ioi_comp_mul_left_iff _ _ bp]
    apply ((shell_int hr _ hi N 1 le_rfl).const_mul ((2:ℝ)^N / (B*c^2))).mono'
    · apply (show Measurable (fun y : ℝ => z (max R (B*y)) ^ 2 / (B*y)) from
        ((mz.comp (measurable_const.mul measurable_id)).pow_const _).div
        (measurable_const.mul measurable_id)).aestronglyMeasurable.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      simp only [max_eq_right (top.trans (mul_le_mul_of_nonneg_left (le_of_lt hx) bp.le))]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' := hr.trans (mem_Ioi.mp hx)
    have h := UV.LocalLaws.diff_cost F hx' N 1 le_rfl
    rw [one_mul] at h
    have hs := pow_le_pow_left₀ (div_nonneg hc.le hx'.le) (hl x (le_of_lt hx)) 2
    rw [sq_abs] at hs
    have ht := compare (F:=F) hz hp (le_of_lt hx) hx' le_rfl N (le_refl B)
    have aux := (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hs hx'.le).trans h) (sq_nonneg (z (B*x))))
    rw [mul_left_comm (z (B*x)^2) ((2:ℝ)^N)] at aux
    have b := aux.trans (mul_le_mul_of_nonneg_left ht (by positivity))
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ z (B*x)^2/(B*x))]
    field_simp at b ⊢
    exact b
  have hnear : IntegrableOn (fun x => z x ^ 2 / x) (Ioc R (B*R)) := by
    refine (integrableOn_const (C:=z R ^ 2 / R) measure_Ioc_lt_top.ne).mono'
      ?_ ?_
    · apply ((mz.pow_const 2).div measurable_id).aestronglyMeasurable.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      simp only [id,max_eq_right hx.1.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have h := hx.1.le
    have h' := hr.trans_le h
    rw [Real.norm_of_nonneg (by positivity)]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (hp x h) (hz (mem_Ici.mpr le_rfl) h h) 2) h'.le).trans (div_le_div_of_nonneg_left (sq_nonneg _) hr h)
  exact (hnear.union htail).mono_set (fun x hx => by
    rcases le_or_gt x (B*R) with h|h
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr h)

theorem weighted_ring (ρ : Measure ℝ) (P : Polynomial ℝ) (g : ℝ → Polynomial ℝ)
    {sign : ℝ} (sg : |sign|=1) (m : ℕ) (hr : 0<R)
    (hs : ∀ᵐ s ∂ρ,0≤s) {a b : ℝ} (ha : 0<a) (hb : a≤b) (hbr : b≤R)
    (fin : ρ (Icc a b)≠⊤) (pos : ρ (Icc a b)≠0)
    (hP : P.natDegree<m+1) (hG : ∀ᵐ s ∂ρ,(g s).natDegree<m+1)
    (hF : ∀ x≥R, Integrable (fun s => (s+x)⁻¹-(g s).eval x) ρ)
    (hz : AntitoneOn z (Ici R)) (hp : ∀ x ≥ R, 0 ≤ z x)
    (hi : IntegrableOn (weighted z (dispersion ρ P g sign)) (Ioi R)) :
    IntegrableOn (fun x => z x ^ 2 / x) (Ioi R) := by
  have hd : 0 < bandConstant m a/b*ρ.real (Icc a b) := mul_pos
    (div_pos (bandConstant_pos ha _) (ha.trans_le hb)) (ENNReal.toReal_pos pos fin)
  refine weighted_difference hr hz hp (m+1) hd ?_ hi
  intro x hx
  obtain ⟨h,e⟩ := dispersion_difference ρ P g sg (m+1) hr hP hs hG hF hx
  rw [e]
  exact reciprocal_band ρ m hr hs ha hb hbr fin hx h

end UV.LocalLaws
