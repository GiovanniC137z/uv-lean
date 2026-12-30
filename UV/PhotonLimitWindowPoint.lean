import UV.PhotonMass

/-! Lower spectral weight on a scale interval for the full comparison range. The two resolvents use squared transfers u and a u. No atom or normalization assumption is needed. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PhotonBand.Window

set_option maxHeartbeats 1500000

open UV.PhotonBand

variable {u a s : ℝ}

def window (a u : ℝ) := Ioo (a*u) (u/a)

theorem point (hu : 0 < u) (ha : 0 < a) (hs : 0 ≤ s) :
    u * (u+s)⁻¹ ≤ (window a u).indicator (fun _ => (1:ℝ)) s +
      a + 2*(a*u)* (a*u+s)⁻¹ := by
  have top : u * (u+s)⁻¹ ≤ 1 := by
    rw [←div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  have pos : 0 ≤ 2*(a*u)*(a*u+s)⁻¹ := by positivity
  have hi : 0 ≤ (window a u).indicator (fun _ => (1:ℝ)) s :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases hl : a*u < s
  · rcases lt_or_ge s (u/a) with hr|hr
    · rw [indicator_of_mem (show s ∈ window a u from ⟨hl,hr⟩)]
      linarith
    have h : u * (u+s)⁻¹ ≤ a := by
      rw [←div_eq_mul_inv,div_le_iff₀ (by positivity)]
      nlinarith [(div_le_iff₀ ha).mp hr]
    linarith
  have h : 1 ≤ 2*(a*u)*(a*u+s)⁻¹ := by
    rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    linarith
  linarith

end UV.PhotonBand.Window
