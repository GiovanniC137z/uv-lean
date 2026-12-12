import UV.RadFinishCompression
import UV.ThermalFreeDiagonal
import UV.ContinueOrderedTorusShell
import Mathlib.MeasureTheory.Function.L2Space

/-! Physical normal coordinates in each double-occupation row. We use the
free normal eigenbasis (including the full angular coordinate), the compact
free spectrum and the radial Hardy estimate. No estimate for the hopping
interaction occurs in the free data. -/
noncomputable section
open Set Filter Real MeasureTheory ContinuousLinearMap
open scoped ComplexInnerProductSpace Topology ENNReal
namespace UV.RadFinish
open SectorPlane ThermalPair RevisionPairThreshold

abbrev Wave (ι : Type) := OccupationHilbert ι
abbrev Pair (I N : Type) := Wave (Finset I × N)

variable {I N X : Type} [MeasurableSpace X] {μ : Measure X}

structure Normal (N : Type) (μ : Measure X) where
  basis : HilbertBasis N ℂ (Lp ℂ 2 μ)
  e : N → ℝ
  nn : ∀ n, 0 ≤ e n
  proper : ∀ t : ℝ, {n | e n ≤ t}.Finite
  a : X → ℝ
  measurable : Measurable a
  range : ∀ᵐ x ∂μ, 0 < a x ∧ a x ≤ 1
  C : ℝ
  Cpos : 0 < C
  hardy : ∀ v : Wave N, Summable (fun n => (1+e n)*‖v n‖^2) →
    let u := basis.repr.symm v
    Integrable (fun x => ‖u x‖^2 / (a x)^6) μ ∧
    (∫ x, ‖u x‖^2 / (a x)^6 ∂μ) ≤ C * ∑' n, (1+e n)*‖v n‖^2

def tail (k : Spatial) := 1 / (1+‖k‖)^4

structure Slots (I : Type) where
  k : I → Spatial
  summable : Summable (fun i => tail (k i))

variable (S : Slots I) (R : Normal N μ)

theorem Slots.proper (M : ℝ) : {i | ‖S.k i‖ ≤ M}.Finite := by
  have h := S.summable.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (show 0 < 1/(1+|M|)^4 by positivity))
  rw [eventually_iff, mem_cofinite] at h
  apply h.subset
  intro i hi
  change ¬ tail (S.k i) < _
  apply not_lt.mpr
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖S.k i‖)
      (by linarith [show ‖S.k i‖ ≤ M from hi, le_abs_self M]) 4)

theorem sq_coords {ι : Type} (x : Wave ι) :
    HasSum (fun i => ‖x i‖^2) (‖x‖^2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) x

def row (x : Pair I N) (d : Finset I) : Wave N :=
  ⟨fun n => x (d,n), memℓp_gen (by
    simpa using (sq_coords x).summable.prod_factor d)⟩

theorem row_norm (x : Pair I N) :
    HasSum (fun d => ‖row x d‖^2) (‖x‖^2) :=
  (sq_coords x).prod_fiberwise fun d => sq_coords (row x d)

theorem row_add (x y : Pair I N) (d : Finset I) : row (x+y) d = row x d + row y d := by
  ext
  rfl

theorem row_smul (x : Pair I N) (c : ℂ) (d : Finset I) : row (c • x) d = c • row x d := by
  ext
  rfl

def free (m : ℝ) (p : Finset I × N) : ℝ :=
  R.e p.2 + 2 * ∑ i ∈ p.1, massiveEnergy m (S.k i)

theorem free_nn (m : ℝ) (p : Finset I × N) : 0 ≤ free S R m p :=
  add_nonneg (R.nn _) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sqrt_nonneg _))

theorem free_finite (m M : ℝ) : {p | free S R m p ≤ M}.Finite := by
  classical
  let t := (S.proper M).toFinset
  apply ((t.powerset.finite_toSet).prod (R.proper M)).subset
  rintro ⟨d,n⟩ h
  change R.e n + 2 * ∑ i ∈ d, massiveEnergy m (S.k i) ≤ M at h
  have hsum : 0 ≤ ∑ i ∈ d, massiveEnergy m (S.k i) :=
    Finset.sum_nonneg fun _ _ => sqrt_nonneg _
  refine ⟨Finset.mem_powerset.mpr ?_, show R.e n ≤ M by linarith⟩
  intro i hi
  apply (S.proper M).mem_toFinset.mpr
  have hb : ‖S.k i‖ ≤ massiveEnergy m (S.k i) := by
    unfold massiveEnergy
    exact le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hw := Finset.single_le_sum (f:=fun j => massiveEnergy m (S.k j))
    (fun _ _ => sqrt_nonneg _) hi
  change ‖S.k i‖ ≤ M
  linarith [R.nn n]

variable (m : ℝ) {L : ℝ} (hL : 1 ≤ L)

def weight (L : ℝ) (p : Finset I × N) : ℂ :=
  ((√(L+free S R m p))⁻¹ : ℝ)

include hL in
theorem weight_le (p : Finset I × N) : ‖weight S R m L p‖ ≤ 1 := by
  have hp := free_nn S R m p
  rw [weight,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith))

def J := occupationDiagonal (weight S R m L) zero_le_one (weight_le S R m hL)

theorem J_compact : IsCompactOperator (J S R m hL) := by
  apply occupationDiagonal_compact
  intro ε hε
  apply (free_finite S R m (ε⁻¹^2)).subset
  intro p hp
  have hn : 0 < L+free S R m p := by linarith [free_nn S R m p]
  change ε ≤ ‖weight S R m L p‖ at hp
  rw [weight, Complex.norm_real,Real.norm_of_nonneg (by positivity)] at hp
  have hh := pow_le_pow_left₀ (sqrt_nonneg _) ((le_inv_comm₀ hε (by positivity)).mp hp) 2
  rw [sq_sqrt hn.le] at hh
  change free S R m p ≤ _
  linarith

theorem J_injective : Function.Injective (J S R m hL) := by
  intro x y h
  ext p
  have hn : 0 < L+free S R m p := by linarith [free_nn S R m p]
  exact mul_left_cancel₀ (show weight S R m L p ≠ 0 from Complex.ofReal_ne_zero.mpr (by positivity))
    (congrArg (fun z : Pair I N => z p) h)

theorem weighted_norm (x : Pair I N) (p : Finset I × N) :
    (L+free S R m p) * ‖J S R m hL x p‖^2 = ‖x p‖^2 := by
  have hp : 0 < L+free S R m p := by linarith [free_nn S R m p]
  rw [J,occupationDiagonal_apply,weight,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    mul_pow,inv_pow,sq_sqrt hp.le]
  field_simp

theorem weighted_sum (x : Pair I N) :
    HasSum (fun p => (L+free S R m p) * ‖J S R m hL x p‖^2) (‖x‖^2) :=
  (sq_coords x).congr_fun fun p => weighted_norm S R m hL x p

def wave (x : Pair I N) (d : Finset I) : Lp ℂ 2 μ :=
  R.basis.repr.symm (row (J S R m hL x) d)

theorem wave_add (x y : Pair I N) (d : Finset I) :
    wave S R m hL (x+y) d = wave S R m hL x d + wave S R m hL y d := by
  simp only [wave,map_add,row_add]

theorem wave_smul (x : Pair I N) (c : ℂ) (d : Finset I) :
    wave S R m hL (c • x) d = c • wave S R m hL x d := by
  simp only [wave,map_smul,row_smul]

theorem wave_hardy (x : Pair I N) (d : Finset I) :
    let u := wave S R m hL x d
    Integrable (fun t => ‖u t‖^2 / R.a t ^ 6) μ ∧
    (∫ t, ‖u t‖^2 / R.a t ^ 6 ∂μ) ≤ R.C * ‖row x d‖^2 := by
  let v := row (J S R m hL x) d
  have hp (n) : (1+R.e n)*‖v n‖^2 ≤ ‖row x d n‖^2 := by
    rw [show row x d n = x (d,n) from rfl, ← weighted_norm S R m hL]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact add_le_add hL (le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun _ _ => sqrt_nonneg _)))
  have hs := sq_coords (row x d)
  have ht := hs.summable.of_nonneg_of_le (fun n => mul_nonneg
    (add_nonneg zero_le_one (R.nn n)) (sq_nonneg _)) hp
  obtain ⟨hi,h⟩ := R.hardy v ht
  exact ⟨hi,h.trans (mul_le_mul_of_nonneg_left (hs.tsum_eq ▸ ht.tsum_le_tsum hp hs.summable)
    R.Cpos.le)⟩

theorem wave_norm (x : Pair I N) (d : Finset I) :
    let u := wave S R m hL x d
    Integrable (fun t => ‖u t‖^2) μ ∧
      (∫ t, ‖u t‖^2 ∂μ) ≤ L⁻¹ * ‖row x d‖^2 := by
  intro u
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  refine ⟨hi,?_⟩
  have hh : (∫ t, ‖u t‖^2 ∂μ) = ‖u‖^2 := by
    rw [← self_re, L2.inner_def, ← RCLike.re_eq_complex_re, ← integral_re (L2.integrable_inner (𝕜:=ℂ) u u)]
    simp only [RCLike.re_eq_complex_re, self_re]
  rw [hh]
  unfold u wave
  rw [LinearIsometryEquiv.norm_map, ← (sq_coords _).tsum_eq, ← (sq_coords (row x d)).tsum_eq,
    ← tsum_mul_left]
  apply (sq_coords _).summable.tsum_le_tsum _ ((sq_coords _).summable.mul_left _)
  intro n
  rw [show row x d n = x (d,n) from rfl, ← weighted_norm S R m hL, ← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) ((one_le_inv_mul₀ (by linarith : 0 < L)).mpr
    (le_add_of_nonneg_right (free_nn S R m _)))

end UV.RadFinish
