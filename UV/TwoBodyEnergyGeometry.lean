import UV.Kernel
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.Order.IntermediateValue

/-! The actual sum of the two on-shell geo-momentum magnitudes in axial/transverse coordinates,
including its Jacobian and the exact ellipsoidal shell interval. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology ENNReal
namespace UV

def twoBodyAxialEnergy (m p z t : ℝ) : ℝ :=
  sqrt (z ^ 2 + t + m ^ 2) + sqrt ((p - z) ^ 2 + t + m ^ 2)

theorem twoBodyAxialEnergy_continuous (m p z : ℝ) :
    Continuous (twoBodyAxialEnergy m p z) := by unfold twoBodyAxialEnergy; fun_prop

theorem twoBodyAxialEnergy_pos (m p z : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < twoBodyAxialEnergy m p z t := by
  unfold twoBodyAxialEnergy
  exact add_pos (sqrt_pos.2 (by nlinarith [sq_nonneg z, sq_nonneg m]))
    (sqrt_pos.2 (by nlinarith [sq_nonneg (p - z), sq_nonneg m]))

theorem twoBodyAxialEnergy_hasDerivAt (m p z : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (twoBodyAxialEnergy m p z)
      (twoBodyAxialEnergy m p z t /
        (2 * sqrt (z ^ 2 + t + m ^ 2) * sqrt ((p - z) ^ 2 + t + m ^ 2))) t := by
  have hA : 0 < z ^ 2 + t + m ^ 2 := by nlinarith [sq_nonneg z, sq_nonneg m]
  have hB : 0 < (p - z) ^ 2 + t + m ^ 2 := by nlinarith [sq_nonneg (p - z), sq_nonneg m]
  have h1 := (((hasDerivAt_id t).const_add (z ^ 2)).add_const (m ^ 2)).sqrt hA.ne'
  have h2 := (((hasDerivAt_id t).const_add ((p - z) ^ 2)).add_const (m ^ 2)).sqrt hB.ne'
  convert h1.add h2 using 1
  unfold twoBodyAxialEnergy
  simp only [id_eq]
  field_simp [(sqrt_pos.2 hA).ne', (sqrt_pos.2 hB).ne']
  ring

theorem twoBodyAxialEnergy_strictMonoOn (m p z : ℝ) :
    StrictMonoOn (twoBodyAxialEnergy m p z) (Ici 0) := by
  intro t ht v _hv htv
  change 0 ≤ t at ht
  unfold twoBodyAxialEnergy
  apply add_lt_add
  · exact sqrt_lt_sqrt (by nlinarith [sq_nonneg z, sq_nonneg m]) (by linarith)
  · exact sqrt_lt_sqrt (by nlinarith [sq_nonneg (p - z), sq_nonneg m]) (by linarith)


theorem twoBodyAxialEnergy_tendsto_atTop (m p z : ℝ) :
    Tendsto (twoBodyAxialEnergy m p z) atTop atTop := by
  have h : Tendsto (fun t : ℝ => sqrt t) atTop atTop := by
    simpa only [sqrt_eq_rpow] using (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  apply tendsto_atTop_mono _ h
  intro t
  unfold twoBodyAxialEnergy
  exact (sqrt_le_sqrt (by nlinarith [sq_nonneg z, sq_nonneg m])).trans
    (le_add_of_nonneg_right (sqrt_nonneg _))

theorem twoBodyAxialEnergy_image (m p z : ℝ) :
    twoBodyAxialEnergy m p z '' Ioi 0 = Ioi (twoBodyAxialEnergy m p z 0) := by
  apply Subset.antisymm
  · rintro E ⟨t, ht, rfl⟩
    exact twoBodyAxialEnergy_strictMonoOn m p z (a := 0) (b := t) (by norm_num : (0 : ℝ) ∈ Ici 0)
      (show t ∈ Ici 0 from le_of_lt (show 0 < t from ht)) ht
  · exact isPreconnected_Ioi.intermediate_value_Ioi
      (show (𝓝[>] (0 : ℝ)) ≤ 𝓟 (Ioi 0) from inf_le_right)
      (show (atTop : Filter ℝ) ≤ 𝓟 (Ioi 0) from le_principal_iff.mpr (eventually_gt_atTop 0))
      (twoBodyAxialEnergy_continuous m p z).continuousOn
      (((twoBodyAxialEnergy_continuous m p z).tendsto 0).mono_left nhdsWithin_le_nhds)
      (twoBodyAxialEnergy_tendsto_atTop m p z)

theorem twoBody_transverse_energy_substitution (m p z : ℝ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal
      (1 / (4 * sqrt (z ^ 2 + t + m ^ 2) * sqrt ((p - z) ^ 2 + t + m ^ 2))) *
        F (twoBodyAxialEnergy m p z t)) =
    ∫⁻ E : ℝ in Ioi (twoBodyAxialEnergy m p z 0), ENNReal.ofReal (1 / (2 * E)) * F E := by
  have hd (t : ℝ) (ht : t ∈ Ioi 0) :=
    (twoBodyAxialEnergy_hasDerivAt m p z ht).hasDerivWithinAt (s := Ioi 0)
  have hinj := (twoBodyAxialEnergy_strictMonoOn m p z).injOn.mono Ioi_subset_Ici_self
  have hc := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hinj
    (fun E : ℝ => ENNReal.ofReal (1 / (2 * E)) * F E)
  rw [twoBodyAxialEnergy_image] at hc
  rw [hc]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  have hA : 0 < sqrt (z ^ 2 + t + m ^ 2) := sqrt_pos.mpr (by
    have ht0 : 0 < t := ht
    nlinarith [sq_nonneg z, sq_nonneg m])
  have hB : 0 < sqrt ((p - z) ^ 2 + t + m ^ 2) := sqrt_pos.mpr (by
    have ht0 : 0 < t := ht
    nlinarith [sq_nonneg (p - z), sq_nonneg m])
  have hE := twoBodyAxialEnergy_pos m p z ht
  rw [abs_of_pos (div_pos hE (by positivity)), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ twoBodyAxialEnergy m p z t /
      (2 * sqrt (z ^ 2 + t + m ^ 2) * sqrt ((p - z) ^ 2 + t + m ^ 2)))]
  congr 1
  congr 1
  field_simp
  ring

theorem sum_sqrt_lt_iff_discriminant {A B E : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 < E) :
    sqrt A + sqrt B < E ↔ 0 < E ^ 2 - A - B ∧ 4 * A * B < (E ^ 2 - A - B) ^ 2 := by
  have ha := sqrt_nonneg A
  have hb := sqrt_nonneg B
  have hasq := sq_sqrt hA
  have hbsq := sq_sqrt hB
  have hab : 0 ≤ sqrt A * sqrt B := mul_nonneg ha hb
  have hsq : (sqrt A * sqrt B) ^ 2 = A * B := by rw [mul_pow, hasq, hbsq]
  constructor
  · intro h
    have hs : (sqrt A + sqrt B) ^ 2 < E ^ 2 :=
      (sq_lt_sq₀ (add_nonneg ha hb) hE.le).mpr h
    have hd : 2 * (sqrt A * sqrt B) < E ^ 2 - A - B := by nlinarith
    have hdsq := (sq_lt_sq₀ (by positivity : 0 ≤ 2 * (sqrt A * sqrt B))
      (by linarith : 0 ≤ E ^ 2 - A - B)).mpr hd
    exact ⟨by linarith, by nlinarith⟩
  · rintro ⟨hd, hdsq⟩
    have hx : 2 * (sqrt A * sqrt B) < E ^ 2 - A - B := by nlinarith
    nlinarith [sq_nonneg (E - (sqrt A + sqrt B))]


theorem twoBodyAxialEnergy_above_threshold (m p z E : ℝ)
    (h : twoBodyAxialEnergy m p z 0 < E) : 0 < E ∧ 4 * m ^ 2 < E ^ 2 - p ^ 2 := by
  let A := z ^ 2 + m ^ 2
  let B := (p - z) ^ 2 + m ^ 2
  let C := z * (p - z) + m ^ 2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hprod : (sqrt A * sqrt B) ^ 2 = A * B := by rw [mul_pow, sq_sqrt hA, sq_sqrt hB]
  have hC : C ^ 2 ≤ A * B := by
    have hi : C ^ 2 + (m * (p - 2 * z)) ^ 2 = A * B := by dsimp only [A, B, C]; ring
    nlinarith [sq_nonneg (m * (p - 2 * z))]
  have hcross : C ≤ sqrt A * sqrt B := by
    by_contra hn
    have hl := lt_of_not_ge hn
    have hnon : 0 ≤ sqrt A * sqrt B := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
    have hh := (sq_lt_sq₀ hnon (hnon.trans hl.le)).mpr hl
    nlinarith
  have hroot : 0 ≤ sqrt A + sqrt B := add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have hh : sqrt A + sqrt B < E := by simpa only [twoBodyAxialEnergy, add_zero, A, B] using h
  have hE : 0 < E := lt_of_le_of_lt hroot hh
  have hsq := (sq_lt_sq₀ hroot hE.le).mpr hh
  have ha := sq_sqrt hA
  have hb := sq_sqrt hB
  dsimp only [A, B, C] at *
  exact ⟨hE, by nlinarith⟩

def twoBodyBeta (m s : ℝ) : ℝ := sqrt (1 - 4 * m ^ 2 / s)

theorem twoBodyBeta_pos {m s : ℝ} (hs : 4 * m ^ 2 < s) : 0 < twoBodyBeta m s := by
  have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hs
  unfold twoBodyBeta
  apply sqrt_pos.mpr
  exact sub_pos.mpr ((div_lt_one hs0).mpr hs)

theorem twoBodyBeta_sq {m s : ℝ} (hs : 4 * m ^ 2 < s) :
    twoBodyBeta m s ^ 2 = 1 - 4 * m ^ 2 / s := by
  unfold twoBodyBeta
  exact sq_sqrt (by
    have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hs
    exact (sub_pos.mpr ((div_lt_one hs0).mpr hs)).le)

theorem twoBodyAxialEnergy_threshold_iff {m p E : ℝ} (hE : 0 < E)
    (hs : 4 * m ^ 2 < E ^ 2 - p ^ 2) (z : ℝ) :
    twoBodyAxialEnergy m p z 0 < E ↔
      |z - p / 2| < E * twoBodyBeta m (E ^ 2 - p ^ 2) / 2 := by
  let s := E ^ 2 - p ^ 2
  let R := E * twoBodyBeta m s / 2
  have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hs
  have hR : 0 < R := by dsimp only [R]; exact div_pos (mul_pos hE (twoBodyBeta_pos hs)) (by norm_num)
  have hR2 : R ^ 2 = E ^ 2 / 4 * (1 - 4 * m ^ 2 / s) := by
    dsimp only [R]
    rw [div_pow, mul_pow, twoBodyBeta_sq hs]
    ring
  have hRbound : R ^ 2 ≤ E ^ 2 / 4 := by
    rw [hR2]
    have hh : 0 ≤ 4 * m ^ 2 / s := by positivity
    nlinarith [sq_nonneg E]
  have hdisc : (E ^ 2 - (z ^ 2 + m ^ 2) - ((p - z) ^ 2 + m ^ 2)) ^ 2 -
      4 * (z ^ 2 + m ^ 2) * ((p - z) ^ 2 + m ^ 2) =
      4 * s * (R ^ 2 - (z - p / 2) ^ 2) := by
    rw [hR2]
    field_simp
    dsimp only [s]
    ring
  have he := sum_sqrt_lt_iff_discriminant
    (by positivity : 0 ≤ z ^ 2 + m ^ 2) (by positivity : 0 ≤ (p - z) ^ 2 + m ^ 2) hE
  change twoBodyAxialEnergy m p z 0 < E ↔ |z - p / 2| < R
  simp only [twoBodyAxialEnergy, add_zero]
  rw [he]
  constructor
  · rintro ⟨_hd, hdsq⟩
    have hw : (z - p / 2) ^ 2 < R ^ 2 := by nlinarith
    exact abs_lt_of_sq_lt_sq hw hR.le
  · intro habs
    have hw : (z - p / 2) ^ 2 < R ^ 2 := by
      rw [sq_lt_sq, abs_of_pos hR]
      exact habs
    constructor
    · dsimp only [s] at hs0
      nlinarith
    · nlinarith

end UV
