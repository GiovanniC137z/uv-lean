import UV.LogShell

/-! The printed physical count, including the zero mode and the uniform large-radius boundary remainder. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkMarks
namespace UV.LogProfile
local notation "V" => OSFourSpace
variable {a m δ σ R L κ r : ℝ}



variable {y Ω : ℝ}

def modes (b : NormalReciprocalBasis) (κ r y : ℝ) :=
  {k : NormalReciprocalLattice b | 2*κ*r*‖(k:V)‖^2 ≤ y}

theorem scaled_ball (b : NormalReciprocalBasis) (hk : 0<κ) (hr : 0<r) (hy : 0≤y) :
    modes b κ r y = {k : NormalReciprocalLattice b | ‖(k:V)‖ ≤ sqrt (y/(2*κ*r))} := by
  ext k
  exact ((le_div_iff₀' (by positivity : 0<2*κ*r)).symm.trans
    (le_sqrt (norm_nonneg _) (by positivity)).symm)

theorem count_estimate (b : NormalReciprocalBasis) (hv : Ω * cellVolume b = (2*π)^4) :
    ∃ C : ℝ, 0<C ∧ ∀ κ r y : ℝ, 0<κ → 0<r → 0≤y →
      (modes b κ r y).Finite ∧
      |((modes b κ r y).ncard:ℝ) - Ω*y^2/(128*π^2*(κ*r)^2)| ≤
        C*(1+(y/(κ*r))^((3:ℝ)/2)) := by
  obtain ⟨C,hC,H⟩ := boundary b
  refine ⟨C,hC,fun κ r y hk hr hy => ?_⟩
  let R := sqrt (y/(2*κ*r))
  rw [scaled_ball b hk hr hy]
  have hf := finite_window b R
  refine ⟨hf,?_⟩
  have hb := cellVolume_pos b
  have he : R^4*(π^2/2)/cellVolume b= Ω*y^2/(128*π^2*(κ*r)^2) := by
    have hv' : Ω = (2*π)^4/cellVolume b := (eq_div_iff hb.ne').mpr hv
    rw [hv', show R^4 = (R^2)^2 by ring,sq_sqrt (by positivity : 0≤y/(2*κ*r))]
    field_simp
    ring
  have hs : R^3 ≤ (y/(κ*r))^((3:ℝ)/2) := by
    rw [show (3:ℝ)/2=1/2*↑(3:ℕ) by norm_num, Real.rpow_mul (by positivity),
      Real.rpow_natCast,←Real.sqrt_eq_rpow]
    have hd : κ*r≤2*κ*r := by nlinarith only [mul_pos hk hr]
    exact pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt (div_le_div_of_nonneg_left hy
      (by positivity) hd)) 3
  rw [←he,Set.ncard_eq_toFinset_card _ hf]
  exact (H R (sqrt_nonneg _)).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left hs _) hC.le)

end UV.LogProfile
