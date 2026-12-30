import UV.MarginalRouting
import UV.MarginalBudget

/-! The joint score is marked once, after routing. Fixed coefficients
are signed and nonzero. No independent normal factors are introduced. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped ENNReal
namespace UV.Marginal

def mark (m τ s : ℝ) := |s|^m * exp (-τ*s^2)
def value (last : ℝ) (cs : List ℝ) (m τ : ℝ) :=
  route last cs (fun s => ENNReal.ofReal (mark m τ s))
def P (n : ℕ) (m τ : ℝ) := ∫⁻ s, ENNReal.ofReal (profile n s * mark m τ s)

theorem mark_pos (m τ s : ℝ) : 0 ≤ mark m τ s := by unfold mark; positivity
theorem mark_meas (m τ : ℝ) : Measurable (fun s => ENNReal.ofReal (mark m τ s)) := by
  unfold mark; fun_prop

theorem profile_marked (n : ℕ) {m : ℝ} (hm : 0 ≤ m) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ τ ∈ Ioc (0:ℝ) 1,
      ENNReal.ofReal a * ENNReal.ofReal (budget n m τ) ≤ P n m τ ∧
      P n m τ ≤ ENNReal.ofReal b * ENNReal.ofReal (budget n m τ) := by
  obtain ⟨a,b,ha,hb,e⟩ := profile_full_integral n hm
  refine ⟨a*(1/4:ℝ)^(degree n m),b*(2:ℝ)^(degree n m),by positivity,by positivity,?_⟩
  intro τ ht
  obtain ⟨i,l,u⟩ := e _ (radius_ge ht)
  have es : P n m τ = ENNReal.ofReal (∫ s, weighted n m (radius τ) s) := by
    have p : 0 ≤ᶠ[ae volume] weighted n m (radius τ) := .of_forall fun s =>
      mul_nonneg (by positivity) (profile_pos _ _).le
    rw [ofReal_integral_eq_lintegral_ofReal i p]
    refine lintegral_congr fun s => ?_
    rw [mark,weighted,rescale ht.1,mul_comm (profile _ _)]
  obtain ⟨_,z,w⟩ := scale_compare ht n m
  rw [es,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),mul_assoc,
    mul_assoc b]
  exact ⟨ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left z ha.le).trans l),
    ENNReal.ofReal_le_ofReal (u.trans (mul_le_mul_of_nonneg_left w hb.le))⟩

theorem full_comparison {last : ℝ} (hl : last ≠ 0) {cs : List ℝ} (hs : ∀ c ∈ cs, c ≠ 0)
    (m : ℝ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ τ : ℝ,
      ENNReal.ofReal a * P cs.length m τ ≤ value last cs m τ ∧
      value last cs m τ ≤ ENNReal.ofReal b * P cs.length m τ := by
  obtain ⟨_,a,b,ha,hb,e⟩ := density_fits hl hs
  refine ⟨a,b,ha,hb,?_⟩
  intro τ
  rw [value,push_score hl hs (mark_meas _ _),P,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  constructor
  · refine lintegral_mono (fun s => ?_)
    rw [ENNReal.ofReal_mul (profile_pos _ _).le,←mul_assoc,←ENNReal.ofReal_mul ha.le]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (e s).1) bot_le
  refine lintegral_mono (fun s => ?_)
  rw [ENNReal.ofReal_mul (profile_pos _ _).le,←mul_assoc,←ENNReal.ofReal_mul hb.le]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (e s).2) bot_le

theorem many_marks {last : ℝ} (hl : last ≠ 0) {cs : List ℝ} (hs : ∀ c ∈ cs, c ≠ 0)
    {m : ℝ} (hm : 0 ≤ m) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ τ ∈ Ioc (0:ℝ) 1,
      ENNReal.ofReal a * ENNReal.ofReal (budget cs.length m τ) ≤ value last cs m τ ∧
      value last cs m τ ≤ ENNReal.ofReal b * ENNReal.ofReal (budget cs.length m τ) := by
  obtain ⟨a,b,ha,hb,e⟩ := full_comparison hl hs m
  obtain ⟨u,w,hu,hw,g⟩ := profile_marked cs.length hm
  refine ⟨a*u,b*w,by positivity,by positivity,?_⟩
  intro τ ht
  rw [ENNReal.ofReal_mul ha.le,ENNReal.ofReal_mul hb.le,mul_assoc,mul_assoc (ENNReal.ofReal b)]
  exact ⟨(mul_le_mul_of_nonneg_left (g τ ht).1 bot_le).trans (e τ).1,
    (e τ).2.trans (mul_le_mul_of_nonneg_left (g τ ht).2 bot_le)⟩

end UV.Marginal
