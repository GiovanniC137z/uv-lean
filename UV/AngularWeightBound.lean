import UV.AngularClosedMark

/-! Concentrate the total radial power at a minimal radius and
integrate each possible mark by the closed heat identity. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ChargedBridge UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
open UV.ChargedSurvival UV.ExpandedNormalWord
namespace UV.AngularWord

local notation "R" => Ioc (0:ℝ) 1
local notation "μ" => radialMeasure
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩

variable {n : ℕ}

def weight (p x : ℝ) := ENNReal.ofReal (x^(-p))

theorem weight_meas (p : ℝ) : Measurable (weight p) :=
  (show Measurable (fun x : ℝ => x ^ (-p)) by fun_prop).ennreal_ofReal

theorem weight_at (p : Fin (n+1) → ℝ) {r : ℝ} (hr : 0<r) :
    ∏ i, weight (p i) r = weight (∑ i,p i) r := by
  simp only [weight, ←Finset.sum_neg_distrib,rpow_sum_of_pos hr]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => rpow_nonneg hr.le _]

theorem weight_anti {p r s : ℝ} (hp : 0≤p) (hr : 0<r) (hrs : r≤s) :
    weight p s ≤ weight p r :=
  ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_nonpos hr hrs (neg_nonpos.mpr hp))

theorem weight_le_marks {p r : Fin (n+1) → ℝ} (hp : ∀ i,0≤p i) (hr : ∀ i, r i∈R) :
    radialWordWeight p r ≤ ∑ i, weight (∑ a,p a) (r i) := by
  obtain ⟨i,hi,hmin⟩ := Finset.univ.exists_min_image r Finset.univ_nonempty
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le _) hi)
  rw [←weight_at p (hr i).1]
  exact Finset.prod_le_prod' fun a ha => weight_anti (hp a) (hr i).1 (hmin a ha)

def marked (S : NormalWordSpectra) (P U : ℝ) (h : ℕ) :=
  ∫⁻ x, weight P x * ENNReal.ofReal (modeHeatKernel S ((h:ℤ)+1) U x x) ∂μ

theorem mixed_to_single (S : NormalWordSpectra) {p u : Fin (n+1) → ℝ}
    (hp : ∀ i,0≤p i) (hu : ∀ i,0<u i) {m : Fin (n+1) → ℤ} {h : ℕ}
    (hm : ∀ i, ((h:ℤ)+1) ≤ |m i|) :
    (∫⁻ z, radialHeatWordIntegrand S p m u z ∂cube (n+1)) ≤
      (n+1:ℕ)*marked S (∑ a,p a) (∑ a,u a) h := by
  have hj : (h:ℤ)+1≠0 := by omega
  obtain ⟨b,hb⟩ := from_spectra S hj
  let d := data b
  let P := ∑ a,p a
  let f := fun (i : Fin (n+1)) z => weight P (z i)*cycle d u z
  have hf : ∀ i, Measurable (f i) := fun i =>
    ((weight_meas P).comp (measurable_pi_apply i)).mul (cycle_meas d u)
  calc
    _ ≤ ∫⁻ z, ∑ i,f i z ∂cube (n+1) := by
      apply lintegral_mono_ae
      filter_upwards [ae_cube (n+1)] with z hz
      simp only [f,←Finset.sum_mul]
      apply mul_le_mul' (weight_le_marks hp hz)
      apply Finset.prod_le_prod'
      intro i _
      have hmi : m i ≠ 0 := by
        intro he
        have HH := hm i
        rw [he,abs_zero] at HH
        omega
      have he := antitone S hj hmi (by rw [abs_of_pos (show (0:ℤ)<h+1 by omega)]; exact hm i)
        (hu i) (hz i) (hz (i+1))
      rw [hb] at he
      exact ENNReal.ofReal_le_ofReal he
    _ = ∑ _i : Fin (n+1), marked S (∑ a,p a) (∑ a,u a) h := by
      rw [lintegral_finset_sum _ (f:=f) (fun i _ => hf i)]
      apply Finset.sum_congr rfl
      intro i _
      rw [marked,hb]
      exact cycle_integral d u hu (weight P) (weight_meas P) i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end UV.AngularWord
