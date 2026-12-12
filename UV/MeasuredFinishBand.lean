import UV.PhotonPositiveBand
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Quantitative leading photon and Coulomb tests for positive spectra. -/
noncomputable section
namespace UV.MeasuredFinish
open MeasureTheory Set Real PhotonSewing
open scoped ENNReal
variable {σ : Measure ℝ} {a b X Y : ℝ}

theorem two_transfers (hσ : ∀ᵐ s ∂σ,a≤s) (ha : 0<a)
    (hX : 0<X) (hY : X<Y) (δ : ℝ)
    (hi : ∀ x>0, Integrable (fun s => x/(x+s)) σ) :
    a*(Y-X)/(X*(Y+a)) * (scaled σ δ X-scaled σ δ 0) ≤
    scaled σ δ Y-scaled σ δ X := by
  have hy := hX.trans hY
  simp only [scaled,zero_div,integral_zero,add_zero,
    add_sub_add_left_eq_sub]
  rw [add_comm δ,add_sub_cancel_right,←integral_const_mul,←integral_sub (hi Y hy) (hi X hX)]
  apply integral_mono_ae ((hi X hX).const_mul _) ((hi Y hy).sub (hi X hX))
  filter_upwards [hσ] with s hs
  have hp := ha.trans_le hs
  simp only [Pi.sub_apply]
  field_simp
  nlinarith only [mul_nonneg (mul_nonneg hy.le (sub_nonneg.mpr hY.le)) (sub_nonneg.mpr hs)]

theorem massive_band [IsFiniteMeasure σ] (hσ : ∀ᵐ s ∂σ, 0<s) (ha : 0<a)
    (hX : 0<X) (δ : ℝ) (hc : δ+σ.real univ=0) :
    |scaled σ δ X|=∫ s,s/(X+s) ∂σ ∧
      a*σ.real (Icc a b)/(X+b)≤|scaled σ δ X| := by
  have hi : Integrable (fun s => s/(X+s)) σ := by
    apply (integrable_const 1).mono' ((by fun_prop : Measurable _).aestronglyMeasurable)
    filter_upwards [hσ] with s hs
    rw [norm_eq_abs,abs_of_pos (by positivity)]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hp : (0 : ℝ → ℝ) ≤ᵐ[σ] fun s => s/(X+s) := hσ.mono fun _ h => by dsimp; positivity
  have he : scaled σ δ X = -(∫ s,s/(X+s) ∂σ) := by
    have r : (fun s => X/(X+s)) =ᵐ[σ] fun s => 1-s/(X+s) := by
      filter_upwards [hσ] with s hs
      field_simp; ring
    rw [scaled,integral_congr_ae r,integral_sub (integrable_const _) hi,integral_const,smul_eq_mul]
    linarith
  rw [he,abs_neg,abs_of_nonneg (integral_nonneg_of_ae hp)]
  refine ⟨rfl,le_trans ?_ (setIntegral_le_integral (s:=Icc a b) hi hp)⟩
  have aux : (∫ _ in Icc a b, a/(X+b) ∂σ) ≤ ∫ s in Icc a b, s/(X+s) ∂σ := by
    apply integral_mono_ae (integrable_const _) hi.integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have h := ha.trans_le hs.1
    gcongr
    · exact hs.1
    · exact hs.2
  rw [setIntegral_const,smul_eq_mul] at aux
  convert aux using 1; ring

theorem density_band (ha : 0<a) (hX : 0≤X)
    (hf : σ (Icc a b)≠⊤) :
    X*σ.real (Icc a b)/(2*√(X+b))≤ X*∫ s in Icc a b,1/(2*√(X+s)) ∂σ := by
  haveI : IsFiniteMeasure (σ.restrict (Icc a b)) := ⟨by simpa using hf.lt_top⟩
  have i : IntegrableOn (fun s => 1/(2*√(X+s))) (Icc a b) σ := by
    apply (integrable_const (1/(2*√(X+a)))).mono' ((by fun_prop : Measurable _).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_eq_abs,abs_of_nonneg (by positivity)]
    gcongr; exact hs.1
  have aux : (∫ _ in Icc a b, 1/(2*√(X+b)) ∂σ) ≤ ∫ s in Icc a b, 1/(2*√(X+s)) ∂σ := by
    apply integral_mono_ae (integrable_const _) i
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hp := ha.trans_le hs.1
    gcongr; exact hs.2
  rw [setIntegral_const,smul_eq_mul] at aux
  calc _ = X*(σ.real (Icc a b)*(1/(2*√(X+b)))) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left aux hX

abbrev Momentum3 := EuclideanSpace ℝ (Fin 3)

theorem coulomb_infinite {c : ℝ} (hc : 0<c) (hb : 0<b) :
    (∫⁻ k : Momentum3, ENNReal.ofReal (c/√(‖k‖^2+b))) = ⊤ := by
  by_contra hn
  have hi : Integrable (fun k : Momentum3 => c/√(‖k‖^2+b)) :=
    ⟨(by fun_prop : Measurable _).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal]
      · exact lt_top_iff_ne_top.mpr hn
      · exact ae_of_all _ fun _ => by positivity⟩
  rw [integrable_fun_norm_addHaar (E:=Momentum3) volume (f:=fun r : ℝ => c/√(r^2+b))] at hi
  simp only [smul_eq_mul,finrank_euclideanSpace_fin,Nat.reduceSub] at hi
  refine not_integrable_of_inverse_tail (show 0<c/2 by positivity)
    (show 0<b+1 by positivity) ?_ (hi.mono_set (Ioi_subset_Ioi (by positivity)))
  intro r hr
  have r1 : 1<r := by linarith
  have rp : 0<r := by linarith
  have sq : √(r^2+b) ≤ 2*r := by
    rw [sqrt_le_iff]; constructor <;> nlinarith
  calc c/2/r = c/(2*r) := by ring
       _ ≤ c/√(r^2+b) := div_le_div_of_nonneg_left hc.le (by positivity) sq
       _ ≤ _ := le_mul_of_one_le_left (by positivity) (by nlinarith)

theorem kinetic_numerator {p q : ℝ} (ha : 0<a) :
    (q+p)*√((q^2+a)⁻¹)*√((p^2+a)⁻¹) ≤ 2*(√a)⁻¹ := by
  have h (s : ℝ) : s ≤ √(s^2+a) := by
    exact (le_abs_self s).trans (by rw [←sqrt_sq_eq_abs]; gcongr; linarith)
  have h₁ (s : ℝ) : √a≤√(s^2+a) := sqrt_le_sqrt (by nlinarith)
  rw [sqrt_inv,sqrt_inv]
  field_simp
  nlinarith [mul_le_mul (h p) (h₁ q) (sqrt_nonneg _) (sqrt_nonneg _),
    mul_le_mul (h q) (h₁ p) (sqrt_nonneg _) (sqrt_nonneg _)]

end UV.MeasuredFinish
