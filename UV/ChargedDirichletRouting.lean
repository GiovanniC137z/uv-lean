import UV.ChargedDirichletLattice
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Absolute summation at fixed electromagnetic order. Each ordinary vector
vertex has one photon, so its momentum is determined by the two matter
ports. The joint depth integral uses one law for every internal line. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
open UV.FurtherCurvatureShell (TorusMode)
namespace UV.ChargedDirichlet

/-- A matter port either refers to an internal charged line or supplies
a fixed external Fourier momentum. -/
abbrev Port (I : ℕ) := Fin I ⊕ TorusMode

def portValue {I : ℕ} (q : Fin I → TorusMode) : Port I → TorusMode := Sum.elim q id

structure Routing {I P : ℕ} (incoming outgoing : Fin P → Port I)
    (admitted : (Fin I → TorusMode) → (Fin P → TorusMode) → Prop) where
  matter : Fin I → TorusMode
  photon : Fin P → TorusMode
  balance : ∀ j, photon j = portValue matter (outgoing j) - portValue matter (incoming j)
  compatible : admitted matter photon

variable {I P : ℕ} {a b : Fin P → Port I} {ok : (Fin I → TorusMode) → (Fin P → TorusMode) → Prop}

theorem matter_injective : Function.Injective (Routing.matter (incoming:=a) (outgoing:=b) (admitted:=ok)) := by
  rintro ⟨q,p,h,h'⟩ ⟨q',p',g,g'⟩ he
  dsimp at he
  subst q'
  have hp : p = p' := funext fun j => (h j).trans (g j).symm
  subst p'
  rfl

private theorem product_sum (f : TorusMode → ℝ≥0∞) (n : ℕ) :
    (∑' q : Fin n → TorusMode, ∏ i, f (q i)) = (∑' k, f k)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => TorusMode)
    rw [← e.tsum_eq,ENNReal.tsum_prod']
    simp only [e,Fin.consEquiv,Equiv.coe_fn_mk,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
      ENNReal.tsum_mul_left,ih,ENNReal.tsum_mul_right,pow_succ']

def routingMass (m L : ℝ) (r : Routing a b ok) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (lineWeight m L (r.matter i))

/-- Removing the momentum constraints after taking absolute values gives
the I-th power of the single-line bound, including vacuum graphs and I=0. -/
theorem routing_sum {m : ℝ} (hm : 0 < m) :
    ∃ C > 0, ∀ L > 0, (∑' r : Routing a b ok, routingMass m L r) ≤
      ENNReal.ofReal ((C*(1+(L⁻¹)^3))^I) := by
  obtain ⟨C,hC,H⟩ := dirac_line_sum hm
  refine ⟨C,hC,?_⟩
  intro L hL
  obtain ⟨hs,ht⟩ := H L hL
  calc
    _ ≤ ∑' q : Fin I → TorusMode, ∏ i, ENNReal.ofReal (lineWeight m L (q i)) :=
      ENNReal.tsum_comp_le_tsum_of_injective matter_injective _
    _ = (ENNReal.ofReal (∑' k, lineWeight m L k))^I := by
      rw [product_sum (fun k => ENNReal.ofReal (lineWeight m L k)) I,ENNReal.ofReal_tsum_of_nonneg (lineWeight_nonnegative _ _) hs]
    _ ≤ _ := by
      rw [← ENNReal.ofReal_pow (tsum_nonneg (lineWeight_nonnegative _ _))]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (tsum_nonneg (lineWeight_nonnegative _ _)) ht I)

/-- A single inverse moment of order 3I suffices for this absolute
graph majorant; the same positive L is used for every charged line. -/
theorem routing_shared_depth {m : ℝ} (hm : 0 < m) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (moment : (∫⁻ L in Ioc (0:ℝ) 1, ENNReal.ofReal ((L⁻¹)^(3*I)) ∂μ) < ⊤) :
    (∫⁻ L in Ioi (0:ℝ), ∑' r : Routing a b ok, routingMass m L r ∂μ) < ⊤ := by
  obtain ⟨C,hC,H⟩ := routing_sum (a:=a) (b:=b) (ok:=ok) hm
  let K := C^I*2^(I-1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have pw (L : ℝ) (hL : 0 < L) : (C*(1+(L⁻¹)^3))^I ≤ K*(1+(L⁻¹)^(3*I)) := by
    rw [mul_pow, pow_mul]
    have h := add_pow_le (by norm_num : (0:ℝ) ≤ 1) (pow_nonneg (inv_nonneg.mpr hL.le) 3) I
    simpa only [one_pow,K,mul_assoc] using mul_le_mul_of_nonneg_left h (pow_nonneg hC.le I)
  have mt : (∫⁻ L in Ioi (0:ℝ), ENNReal.ofReal ((L⁻¹)^(3*I)) ∂μ) < ⊤ := by
    rw [←Ioc_union_Ioi_eq_Ioi (a:=0) (b:=1) zero_le_one,lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
    apply ENNReal.add_lt_top.mpr ⟨moment,?_⟩
    apply lt_of_le_of_lt (b:=∫⁻ _ in Ioi (1:ℝ), (1:ℝ≥0∞) ∂μ)
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=μ) measurableSet_Ioi] with L hL
      apply (ENNReal.ofReal_le_ofReal _).trans_eq ENNReal.ofReal_one
      exact pow_le_one₀ (inv_nonneg.mpr (zero_lt_one.trans hL).le) (inv_le_one_of_one_le₀ hL.le)
    · simp
  apply lt_of_le_of_lt (b:=∫⁻ L in Ioi (0:ℝ), ENNReal.ofReal K * (1+ENNReal.ofReal ((L⁻¹)^(3*I))) ∂μ)
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=μ) measurableSet_Ioi] with L hL
    apply (H L hL).trans
    refine (ENNReal.ofReal_le_ofReal (pw L hL)).trans_eq ?_
    rw [ENNReal.ofReal_mul hK,ENNReal.ofReal_add zero_le_one (pow_nonneg (inv_nonneg.mpr hL.le) _),ENNReal.ofReal_one]
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left measurable_const]
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    exact ENNReal.add_lt_top.mpr ⟨by simp,mt⟩

end UV.ChargedDirichlet
