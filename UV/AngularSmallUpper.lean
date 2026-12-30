import UV.AngularProfileTop

/-! Uniformity is in all positive duration fractions. -/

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

def F (P t : ℝ) :=
  if P < 5 then t⁻¹ else if P = 5 then t⁻¹*(1+|log t|) else t^(-(P+3)/8)

theorem F_pos (P : ℝ) {t : ℝ} (ht : 0<t) : 0<F P t := by
  unfold F
  split
  · positivity
  split <;> positivity

theorem F_face (P : ℝ) {a : ℝ} (ha : 0<a) :
    F P (a^8) = (a^8)⁻¹*face P a := by
  unfold F face
  split
  · rw [mul_one]
  split
  · rfl
  rw [←rpow_natCast_mul ha.le, ←rpow_natCast a 8,←Real.rpow_neg ha.le,←rpow_add ha]
  push_cast
  ring_nf

def maxCost (n : ℕ) (P : ℝ) :=
  ((n:ℝ)+1)*((n:ℝ)+1)*2 * (256*(topCost P+edgeCost P)+tailCost P)

theorem maxCost_pos (n : ℕ) {P : ℝ} (hp : 0≤P) : 0<maxCost n P := by
  have h1 := topCost_pos hp
  have h2 := edge_pos P
  have h3 := tailCost_pos hp
  unfold maxCost
  positivity

theorem tail_le {a : ℝ} (ha : a∈R) {P : ℝ} (hp : 0≤P) :
    tailCost P / √(a^8) ≤ tailCost P * F P (a^8) := by
  have h8 := pow_le_one₀ ha.1.le ha.2 (n:=8)
  have h8' := pow_pos ha.1 8
  have hx : a^8 ≤ √(a^8) := by simpa only [sqrt_sq h8'.le] using
    (sqrt_le_sqrt (show (a^8)^2 ≤ a^8 by nlinarith))
  rw [F_face P ha.1,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (tailCost_pos hp).le
  have he := one_div_le_one_div_of_le h8' hx
  rw [one_div,one_div] at he
  exact he.trans (le_mul_of_one_le_right (by positivity) (face_one ha P))

theorem small_time_upper {n : ℕ} (S : NormalWordSpectra) {p u : Fin (n+1) → ℝ}
    (s : Fin (n+1) → ℤ) (hp : ∀ i,0≤p i) (hu : ∀ i,0<u i)
    {a : ℝ} (ha : a∈R) (he : ∑ i,u i = a^8) :
    allCharged S p s u ≤ ENNReal.ofReal (maxCost n (∑ i,p i)*F (∑ i,p i) (a^8)) := by
  let P := ∑ i,p i
  have hP : 0≤P := Finset.sum_nonneg fun i _ => hp i
  have h1 := topCost_pos hP
  have h2 := edge_pos P
  have h3 := tailCost_pos hP
  have hq := F_pos P (pow_pos ha.1 8)
  have hf := zero_le_one.trans (face_one ha P)
  have ha0 := ha.1
  refine (upper_integral S s hp hu).trans ?_
  rw [he]
  refine (mul_le_mul' le_rfl (add_le_add
    (mul_le_mul' le_rfl (profile_upper ha hP))
    (ENNReal.ofReal_le_ofReal (tail_le ha hP)))).trans_eq ?_
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
  have hU : upperFactor n = ENNReal.ofReal (((n:ℝ)+1)*((n:ℝ)+1)*2) := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    simp [upperFactor]
  rw [hU, ←ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  change _ = maxCost n P * F P (a^8)
  rw [F_face P ha.1,maxCost]
  ring

end UV.AngularWord
