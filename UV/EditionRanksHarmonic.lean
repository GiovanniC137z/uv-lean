import UV.HarmonicExitResolvent
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Uniform harmonic second-moment remainder, in squared-mass coordinates a = m².
The atom of dζ is at zero, and its continuous part is minus the exit density. -/
noncomputable section
namespace UV.HarmonicExit
open MeasureTheory Set Real Filter

def harmonicA (a x : ℝ) (j : ℕ) :=
  a^2 / (x+a)^j - ∫ v in Ioi a, exitDensity a v * ((a+v)^2 / (x+a+v)^j)

private def scaled (a x : ℝ) (j : ℕ) (v : ℝ) :=
  (a+v)^2 / v^3 * (x / (x+a+v))^j

private theorem bounds {a x v : ℝ} {j : ℕ} (ha : 0<a) (hx : 0<x) (hv : a<v) (hj : j ≠ 0) :
    0 ≤ scaled a x j v ∧ scaled a x j v ≤ 4*x * v^(-2:ℝ) ∧
    scaled a x j v ≤ v⁻¹ + 3*a * v^(-2:ℝ) ∧
    v⁻¹ - 2*j/x ≤ scaled a x j v := by
  have hp := ha.trans hv
  have hu : x/(x+a+v) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have ht : 0 ≤ x/(x+a+v) := by positivity
  unfold scaled
  rw [Real.rpow_neg hp.le,Real.rpow_two]
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · refine (mul_le_mul (show (a+v)^2 / v^3 ≤ 4/v from ?_)
      ((pow_le_of_le_one ht hu hj).trans (show x/(x+a+v) ≤ x/v from
        div_le_div_of_nonneg_left hx.le hp (by linarith))) (by positivity)
      (by positivity)).trans ?_
    · field_simp
      nlinarith
    · field_simp
      exact le_rfl
  · refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht hu)).trans ?_
    field_simp
    nlinarith
  · have hl : 1 - 2*v/x ≤ x/(x+a+v) := by field_simp; nlinarith
    have hb := one_add_mul_le_pow (show -2 ≤ x/(x+a+v)-1 by linarith) j
    rw [show 1 + (x/(x+a+v)-1) = x/(x+a+v) by ring] at hb
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show v⁻¹ ≤ (a+v)^2/v^3 by field_simp; nlinarith) (by positivity))
    calc
      _ = v⁻¹ * (1 + (j:ℝ) * (-(2*v/x))) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg j))) hb)
        (by positivity)

private theorem integrated {a x : ℝ} {j : ℕ} (ha : 0<a) (hax : a≤x) (hj : j ≠ 0) :
    IntegrableOn (scaled a x j) (Ioi a) ∧
    log (x/a) - 2*j ≤ ∫ v in Ioi a, scaled a x j v ∧
    (∫ v in Ioi a, scaled a x j v) ≤ log (x/a) + 7 := by
  have hx := ha.trans_le hax
  have hi := integrableOn_Ioi_rpow_of_lt (show (-2:ℝ)< -1 by norm_num) ha
  have hg : IntegrableOn (scaled a x j) (Ioi a) := by
    apply (hi.integrable.const_mul (4*x)).mono' (by unfold scaled; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have h := bounds ha hx hv hj
    rw [Real.norm_of_nonneg h.1]
    exact h.2.1
  refine ⟨hg, ?_⟩
  have hr (y : ℝ) (hy : 0<y) : (∫ v in Ioi y, v^(-2:ℝ)) = y⁻¹ := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hy]
    norm_num
    exact Real.rpow_neg_one y
  have ht := hg.mono_set (Ioi_subset_Ioi hax)
  have hb := hg.mono_set (show Ioc a x ⊆ Ioi a from fun _ h => h.1)
  have hu := hi.mono_set (show Ioc a x ⊆ Ioi a from fun _ h => h.1)
  have hd : Disjoint (Ioc a x) (Ioi x) := disjoint_left.mpr fun _ h k => not_lt.mpr h.2 k
  have hsum := setIntegral_union hd measurableSet_Ioi hb ht
  rw [Ioc_union_Ioi_eq_Ioi hax] at hsum
  have htail := setIntegral_mono_on ht
    ((hi.mono_set (Ioi_subset_Ioi hax)).integrable.const_mul (4*x))
    measurableSet_Ioi (fun _ hv => (bounds ha hx (lt_of_le_of_lt hax hv) hj).2.1)
  rw [integral_const_mul,hr x hx,show 4*x*x⁻¹ = 4 by field_simp] at htail
  have htn : 0 ≤ ∫ v in Ioi x, scaled a x j v := setIntegral_nonneg measurableSet_Ioi
    (fun _ hv => (bounds ha hx (lt_of_le_of_lt hax hv) hj).1)
  have hil : IntegrableOn (fun v : ℝ => v⁻¹) (Ioc a x) :=
    (continuousOn_id.inv₀ (s := Icc a x) (fun _ h => (ha.trans_le h.1).ne')).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hupp := setIntegral_mono_on hb (hil.integrable.add (hu.integrable.const_mul (3*a)))
    measurableSet_Ioc (fun _ hv => (bounds ha hx hv.1 hj).2.2.1)
  have hc : IntegrableOn (fun _ : ℝ => 2*(j:ℝ)/x) (Ioc a x) := integrableOn_const (by simp)
  have hlow := setIntegral_mono_on (hil.integrable.sub hc) hb
    measurableSet_Ioc (fun _ hv => (bounds ha hx hv.1 hj).2.2.2)
  have hlog : (∫ v in Ioc a x, v⁻¹) = log (x/a) := by
    rw [← intervalIntegral.integral_of_le hax, integral_inv_of_pos ha hx]
  have hk := setIntegral_union hd measurableSet_Ioi hu (hi.mono_set (Ioi_subset_Ioi hax))
  rw [Ioc_union_Ioi_eq_Ioi hax,hr a ha,hr x hx] at hk
  change (∫ v in Ioc a x, scaled a x j v) ≤ ∫ v in Ioc a x, v⁻¹ + 3*a * v^(-2:ℝ) at hupp
  rw [integral_add hil (hu.integrable.const_mul (3*a)),hlog,integral_const_mul] at hupp
  change (∫ v in Ioc a x, v⁻¹ - 2*(j:ℝ)/x) ≤ ∫ v in Ioc a x, scaled a x j v at hlow
  rw [integral_sub hil hc,hlog,setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hax),
    smul_eq_mul] at hlow
  have hl : (x-a)*(2*(j:ℝ)/x) ≤ 2*j := by field_simp; nlinarith [mul_nonneg ha.le (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have hm := mul_le_mul_of_nonneg_left (show (∫ v in Ioc a x, v^(-2:ℝ)) ≤ a⁻¹ by
    linarith [inv_pos.mpr hx]) (show 0 ≤ 3*a by positivity)
  rw [show 3*a*a⁻¹ = 3 by field_simp] at hm
  constructor <;> linarith

/-- Explicit bounded error in the harmonic second moment, uniform in x ≥ m² > 0.
This includes both manuscript cases j = 3 and j = 4. -/
theorem harmonicA_log {a x : ℝ} {j : ℕ} (ha : 0<a) (hax : a≤x) (hj : j ≠ 0) :
    IntegrableOn (fun v => exitDensity a v * ((a+v)^2 / (x+a+v)^j)) (Ioi a) ∧
    |x^j/a^2 * harmonicA a x j + 2*log (x/a)| ≤ 15 + 4*(j:ℝ) := by
  have hx := ha.trans_le hax
  obtain ⟨hi,hl,hu⟩ := integrated ha hax hj
  have he : (fun v => exitDensity a v * ((a+v)^2 / (x+a+v)^j)) =
      (fun v => (2*a^2/x^j) * scaled a x j v) := by
    funext v
    unfold scaled exitDensity
    rw [div_pow]
    simp only [div_eq_mul_inv]
    have hp : x^j * (x^j)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    linear_combination -(2*a^2*(v^3)⁻¹*(a+v)^2*((x+a+v)^j)⁻¹) * hp
  unfold harmonicA
  rw [he,integral_const_mul]
  refine ⟨hi.integrable.const_mul _,?_⟩
  rw [show x^j/a^2 * (a^2/(x+a)^j - 2*a^2/x^j * (∫ v in Ioi a, scaled a x j v)) =
        (x/(x+a))^j - 2*(∫ v in Ioi a, scaled a x j v) by rw [div_pow]; field_simp]
  have hp : 0 ≤ (x/(x+a))^j := by positivity
  have hq : (x/(x+a))^j ≤ 1 := pow_le_one₀ (by positivity)
    ((div_le_one (by positivity)).mpr (by linarith))
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg j (α := ℝ)],by linarith⟩


/-- Change of the two mass-moment terms from the unmarked h = 1 value. -/
def massDifference (a x h : ℝ) :=
  (-4*h^2/3 * harmonicA a x 3 + x*(h^2-2*h)/3 * harmonicA a x 4) -
  (-4/3 * harmonicA a x 3 + x*(1-2)/3 * harmonicA a x 4)

/-- Uniform marked remainder after subtracting the leading logarithm.
The error keeps a factor |h−1| even when the mark approaches one. -/
theorem massDifference_log {a x h : ℝ} (ha : 0<a) (hax : a≤x) (hh : |h| ≤ 1) :
    |x^3/a^2 * massDifference a x h -
      2*log (x/a) * ((h^2-1)+2/3*(h-1))| ≤ 93*|h-1| := by
  have h3 := (harmonicA_log (j:=3) ha hax (by decide)).2
  have h4 := (harmonicA_log (j:=4) ha hax (by decide)).2
  norm_num at h3 h4
  have hp : |h+1| ≤ 2 := (abs_add_le h 1).trans (by rw [abs_one]; linarith)
  have hm : |h-1| ≤ 2 := (abs_sub h 1).trans (by rw [abs_one]; linarith)
  unfold massDifference
  rw [show x^3/a^2 * (-4*h^2/3 * harmonicA a x 3 + x*(h^2-2*h)/3 * harmonicA a x 4 -
       (-4/3 * harmonicA a x 3 + x*(1-2)/3 * harmonicA a x 4)) -
       2*log (x/a) * ((h^2-1)+2/3*(h-1)) =
    (h-1)*((h-1)/3 * (x^4/a^2*harmonicA a x 4 + 2*log (x/a)) -
      4*(h+1)/3 * (x^3/a^2*harmonicA a x 3 + 2*log (x/a))) by ring, abs_mul, mul_comm (93:ℝ)]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
  rw [abs_mul,abs_mul,abs_div,abs_div,abs_mul]
  norm_num
  nlinarith [mul_le_mul hm h4 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2),
    mul_le_mul hp h3 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]

end UV.HarmonicExit
