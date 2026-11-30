import UV.ContinueOrderedTorusShell
import UV.FurtherCoincidentShell
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Independent carrier, sine and reciprocal-lattice momenta for a transverse
bulk contraction on the fixed optical torus. -/

noncomputable section
namespace UV.OpticalBulk
open UV.SectorPlane MeasureTheory Set Real Filter
open scoped ENNReal

/-- Squared endpoint envelope after one order of sine-transform decay.
The spatial displacement and the isometric normal packet supply three
powers of optical depth between the endpoint and its conjugate. -/
def endpointSquare (a P η : ℝ) : ℝ :=
  a^3 * exp (-(2*a*P)) / (1+(a*η)^2)

/-- Two independent real integration variables: normal sine momentum η
and carrier frequency ν. The spatial harmonic mode is fixed. -/
def cost (w : OrderedHopWinding → ℝ → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' k, if k=0 then 0 else ∫⁻ η in Ioi (0:ℝ), ∫⁻ ν, w k η ν

private def upper (b P η ν : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (endpointSquare b P η) * ENNReal.ofReal ((ν^2+P^2)⁻¹)

private theorem normal_mass {b : ℝ} (hb : 0<b) :
    (∫⁻ η : ℝ, ENNReal.ofReal ((1+(b*η)^2)⁻¹)) = ENNReal.ofReal (π / b) := by
  let F := fun x : ℝ => (1+x^2)⁻¹
  have hi := (integrable_comp_mul_left_iff F hb.ne').mpr integrable_inv_one_add_sq
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => by dsimp [F]; positivity)]
  congr 1
  simpa [F,abs_of_pos hb,div_eq_inv_mul] using Measure.integral_comp_mul_left F b

private theorem carrier_mass {P : ℝ} (hP : 0<P) :
    (∫⁻ ν : ℝ, ENNReal.ofReal ((ν^2+P^2)⁻¹)) = ENNReal.ofReal (π / P) := by
  change (∫⁻ ν : ℝ, ENNReal.ofReal (oppositeShellKernel P ν)) = _
  rw [←ofReal_integral_eq_lintegral_ofReal (opposite_shell_kernel_integrable hP)
    (ae_of_all _ fun ν => by dsimp [oppositeShellKernel]; positivity),opposite_shell_kernel_mass hP]

private theorem upper_integral {b P : ℝ} (hb : 0<b) (hP : 0<P) :
    (∫⁻ η in Ioi (0:ℝ), ∫⁻ ν : ℝ, upper b P η ν) ≤
      ENNReal.ofReal (b^2*π^2) * ENNReal.ofReal (exp (-(2*b*P))/P) := by
  apply (setLIntegral_le_lintegral _ _).trans
  simp only [upper,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,carrier_mass hP]
  have split (η : ℝ) : ENNReal.ofReal (endpointSquare b P η) * ENNReal.ofReal (π/P) =
      ENNReal.ofReal (b^3*exp (-(2*b*P))*(π/P)) * ENNReal.ofReal ((1+(b*η)^2)⁻¹) := by
    rw [←ENNReal.ofReal_mul (by unfold endpointSquare; positivity),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold endpointSquare
    ring
  simp only [split,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,normal_mass hb]
  apply le_of_eq
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

private def boxConstant (d A : ℝ) : ℝ := 26*π^2*exp (2*A*d)/(4*d^3)

private theorem upper_budget {d A b : ℝ} (hd : 0<d) (hb : 0<b) (hA : b≤A)
    (δ : Fin 3 → ℝ) (hδ : ∀ i, d≤δ i) :
    cost (fun k => upper b ‖orderedTorusMomentum δ k‖) ≤ ENNReal.ofReal (boxConstant d A) := by
  let P := fun k => ‖orderedTorusMomentum δ k‖
  have hs := (ordered_torus_spatial_chord_budgets hd hδ hb).1
  calc
    _ ≤ ∑' k : OrderedHopWinding, ENNReal.ofReal (b^2*π^2) *
          (if k=0 then 0 else ENNReal.ofReal (exp (-(2*b*P k))/P k)) := by
        apply ENNReal.tsum_le_tsum
        intro k
        by_cases hk : k=0
        · simp [hk]
        · simpa only [if_neg hk] using upper_integral hb (hd.trans_le (ordered_torus_gap hd hδ hk))
    _ ≤ ENNReal.ofReal (b^2*π^2) *
        (ENNReal.ofReal (26/d) * ENNReal.ofReal (exp (2*b*d)/(2*b*d)^2)) := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_left' hs _
    _ ≤ _ := by
        rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ = 26*π^2*exp (2*b*d)/(4*d^3) := by field_simp; ring
          _ ≤ _ := by
            unfold boxConstant
            gcongr

private def width (A : ℝ) (n : ℕ) := A/(2:ℝ)^n

private theorem width_pos {A : ℝ} (hA : 0<A) (n : ℕ) : 0<width A n := by
  unfold width
  positivity

private theorem choose_width {A a : ℝ} (hA : 0<A) (N : ℕ) (hl : width A N ≤ a) (hu : a≤A) :
    ∃ n ≤ N, width A n ≤ a ∧ a ≤ 2*width A n := by
  induction N with
  | zero =>
    refine ⟨0,by omega,hl,?_⟩
    simp [width]
    linarith
  | succ N ih =>
    by_cases h : width A N ≤ a
    · obtain ⟨n,hn,h₁,h₂⟩ := ih h
      exact ⟨n,by omega,h₁,h₂⟩
    · refine ⟨N+1,le_rfl,hl,le_of_lt ?_⟩
      rw [show 2*width A (N+1) = width A N by unfold width; rw [pow_succ]; ring]
      exact lt_of_not_ge h

private theorem square_band {a b P η : ℝ} (hb : 0<b) (h₁ : b≤a) (h₂ : a≤2*b) (hP : 0≤P) :
    endpointSquare a P η ≤ 8*endpointSquare b P η := by
  have ha := hb.trans_le h₁
  have he : exp (-(2*a*P)) ≤ exp (-(2*b*P)) := exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right h₁ hP])
  have hpow : a^3 ≤ 8*b^3 := (pow_le_pow_left₀ ha.le h₂ 3).trans_eq (by ring)
  have hsq : (b*η)^2 ≤ (a*η)^2 := by
    simp only [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le h₁ 2) (sq_nonneg η)
  unfold endpointSquare
  rw [mul_div_assoc',←mul_assoc]
  exact div_le_div₀ (by positivity) (mul_le_mul hpow he (exp_pos _).le (by positivity))
    (by positivity) (by linarith)

theorem cost_mono {w W : OrderedHopWinding → ℝ → ℝ → ℝ≥0∞}
    (h : ∀ k, k≠0 → ∀ η ν, w k η ν ≤ W k η ν) : cost w ≤ cost W := by
  apply ENNReal.tsum_le_tsum
  intro k
  split_ifs with hk
  · rfl
  · exact lintegral_mono (fun η => lintegral_mono (h k hk η))

private theorem cost_sum {s : Finset ℕ} (w : ℕ → OrderedHopWinding → ℝ → ℝ → ℝ≥0∞)
    (hw : ∀ n k, Measurable (Function.uncurry (w n k))) :
    cost (fun k η ν => ∑ n ∈ s, w n k η ν) = ∑ n ∈ s, cost (w n) := by
  unfold cost
  rw [←Summable.tsum_finsetSum (fun n _ => (ENNReal.summable : Summable
    (fun k : OrderedHopWinding => if k=0 then 0 else ∫⁻ η in Ioi (0:ℝ), ∫⁻ ν, w n k η ν)))]
  apply tsum_congr
  intro k
  by_cases hk : k=0
  · simp [hk]
  · simp only [if_neg hk]
    simp_rw [lintegral_finset_sum s (fun n _ => (hw n k).of_uncurry_left)]
    exact lintegral_finset_sum s (fun n _ => (hw n k).lintegral_prod_right')

theorem cost_scale (q : ℝ≥0∞) (hq : q≠⊤) (w : OrderedHopWinding → ℝ → ℝ → ℝ≥0∞) :
    cost (fun k η ν => q*w k η ν) = q*cost w := by
  unfold cost
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  by_cases hk : k=0
  · simp [hk]
  · simp only [if_neg hk,lintegral_const_mul' _ _ hq]

/-- Positive scalar Maxwell line with both endpoint depths allowed to vary
even with all three integration labels. This bounds tensor entries against
unit transverse polarizations. -/
def bulkLine (δ : Fin 3 → ℝ) (a b : OrderedHopWinding → ℝ → ℝ → ℝ)
    (k : OrderedHopWinding) (η ν : ℝ) : ℝ≥0∞ :=
  let P := ‖orderedTorusMomentum δ k‖
  ENNReal.ofReal (sqrt (endpointSquare (a k η ν) P η) * sqrt (endpointSquare (b k η ν) P η) /
    (ν^2+P^2+η^2))

private theorem line_band {A : ℝ} (hA : 0<A) (δ : Fin 3 → ℝ) (N : ℕ)
    {a b : OrderedHopWinding → ℝ → ℝ → ℝ}
    (ha : ∀ k η ν, a k η ν ∈ Icc (width A N) A) (hb : ∀ k η ν, b k η ν ∈ Icc (width A N) A)
    {k : OrderedHopWinding} (hP : 0<‖orderedTorusMomentum δ k‖) (η ν : ℝ) :
    bulkLine δ a b k η ν ≤ 8*∑ n ∈ Finset.range (N+1), upper (width A n) ‖orderedTorusMomentum δ k‖ η ν := by
  let P := ‖orderedTorusMomentum δ k‖
  let S := ∑ n ∈ Finset.range (N+1), endpointSquare (width A n) P η
  have hj (n : ℕ) : 0≤endpointSquare (width A n) P η := by
    unfold endpointSquare
    have := width_pos hA n
    positivity
  have hS : 0≤S := Finset.sum_nonneg (fun n _ => hj n)
  have bound {c : ℝ} (hc : c ∈ Icc (width A N) A) : endpointSquare c P η ≤ 8*S := by
    obtain ⟨n,hn,lo,hi⟩ := choose_width hA N hc.1 hc.2
    apply (square_band (width_pos hA n) lo hi hP.le).trans
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hj j) (Finset.mem_range.mpr (by omega))) (by norm_num)
  have hab : sqrt (endpointSquare (a k η ν) P η)*sqrt (endpointSquare (b k η ν) P η) ≤ 8*S :=
    (mul_le_mul (sqrt_le_sqrt (bound (ha k η ν))) (sqrt_le_sqrt (bound (hb k η ν)))
      (sqrt_nonneg _) (sqrt_nonneg _)).trans_eq (mul_self_sqrt (by positivity))
  have den : 0<ν^2+P^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hP)
  unfold bulkLine
  change ENNReal.ofReal (_ / (ν^2+P^2+η^2)) ≤ _
  calc
    _ ≤ ENNReal.ofReal (8*S / (ν^2+P^2)) := ENNReal.ofReal_le_ofReal
      (div_le_div₀ (by positivity : 0 ≤ 8*S) hab den (le_add_of_nonneg_right (sq_nonneg _)))
    _ = _ := by
      simp only [upper,←Finset.sum_mul]
      rw [show (8:ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ←mul_assoc,←ENNReal.ofReal_sum_of_nonneg (fun n _ => hj n),
        ←ENNReal.ofReal_mul (by norm_num),←ENNReal.ofReal_mul (by positivity : 0≤8*S)]
      rfl

/-- The joint line cost is logarithmic in A/s, uniformly in the two endpoint
depths throughout [s,A]. Integration includes the full propagator at the
bulk frequency sqrt(|p|²+η²), carrier ν and every nonzero lattice momentum. -/
theorem bulk_contraction_log {d A : ℝ} (hd : 0<d) (hA : 0<A) (δ : Fin 3 → ℝ)
    (hδ : ∀ i, d≤δ i) :
    ∃ C : ℝ, 0<C ∧ ∀ {s : ℝ}, 0<s → s≤A →
      ∀ a b : OrderedHopWinding → ℝ → ℝ → ℝ, (∀ k η ν, a k η ν ∈ Icc s A) →
        (∀ k η ν, b k η ν ∈ Icc s A) →
        cost (bulkLine δ a b) ≤ ENNReal.ofReal (C*(2+logb 2 (A/s))) := by
  have hB : 0<boxConstant d A := by unfold boxConstant; positivity
  refine ⟨8*boxConstant d A,by positivity,?_⟩
  intro s hs hsA a b ha hb
  let N := ⌈logb 2 (A/s)⌉₊
  have hlog : 0 ≤ logb 2 (A/s) := logb_nonneg (by norm_num) ((one_le_div hs).mpr hsA)
  have lower : width A N ≤ s := by
    have hh := (logb_le_iff_le_rpow (b:=2) (by norm_num) (div_pos hA hs)).mp (Nat.le_ceil (logb 2 (A/s)))
    rw [rpow_natCast] at hh
    dsimp only [width]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [(div_le_iff₀ hs).mp hh])
  let w := fun n (k : OrderedHopWinding) => upper (width A n) ‖orderedTorusMomentum δ k‖
  have eq : cost (fun k η ν => 8*∑ n ∈ Finset.range (N+1), w n k η ν) =
      8*∑ n ∈ Finset.range (N+1), cost (w n) := by
    rw [cost_scale _ (by norm_num),cost_sum]
    intro n k
    change Measurable (fun z : ℝ × ℝ => upper (width A n) ‖orderedTorusMomentum δ k‖ z.1 z.2)
    unfold upper endpointSquare
    fun_prop
  apply (cost_mono (fun k hk η ν => line_band hA δ N
    (fun k η ν => ⟨lower.trans (ha k η ν).1,(ha k η ν).2⟩)
    (fun k η ν => ⟨lower.trans (hb k η ν).1,(hb k η ν).2⟩)
    (hd.trans_le (ordered_torus_gap hd hδ hk)) η ν)).trans
  change cost (fun k η ν => 8*∑ n ∈ Finset.range (N+1), w n k η ν) ≤ _
  rw [eq]
  calc
    _ ≤ 8*∑ _n ∈ Finset.range (N+1), ENNReal.ofReal (boxConstant d A) := by
      apply mul_le_mul_left'
      exact Finset.sum_le_sum (fun n _ => upper_budget hd (width_pos hA n)
        (div_le_self hA.le (one_le_pow₀ (by norm_num))) δ hδ)
    _ = ENNReal.ofReal ((8*boxConstant d A)*((N:ℝ)+1)) := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_add (by positivity) (by norm_num)]
      norm_num [ENNReal.ofReal_natCast]
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : (N:ℝ)<logb 2 (A/s)+1 := Nat.ceil_lt_add_one hlog
      linarith

end UV.OpticalBulk
