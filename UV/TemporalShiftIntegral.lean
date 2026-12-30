import UV.TemporalBand
import UV.FurtherTemporalAnalytic
import Mathlib.Analysis.NormedSpace.Connected

/-! Strict positive absolute integral on both locked characters. The sign on the external frequency follows the sign on the carrier. -/

noncomputable section
open Complex Filter Matrix Set MeasureTheory
open scoped Topology Matrix Matrix.Norms.Elementwise
namespace UV.TemporalResidues
variable {d : ℕ} {S : Type*} {ν : ℝ}
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ


def signed (b : Bool) (ν : ℝ) := if b then -ν else ν
open private furtherTemporalFrequency_eq from UV.FurtherTemporalAnalytic

theorem character_shift (b : Bool) (u ν : ℝ) :
    furtherTemporalFrequency b u+I*signed b ν=furtherTemporalFrequency b (u+ν) := by
  cases b <;> simp [signed,furtherTemporalFrequency_eq,mul_add]

theorem absolute_band (ε : ChargePlane S → Fin d → ℝ)
    (C Q : ChargePlane S → Mat) (plane : ChargePlane S) (hQ : Q plane≠0) (hn : ν≠0)
    (b : Bool) {a : ℝ} (ha : |ν|<a) :
    0 < ∫ u in Icc a (a+1),
      ‖shifted (ε plane) (C plane) (Q plane) (signed b ν) (furtherTemporalFrequency b u)‖ := by
  let N := shifted (ε plane) (C plane) (Q plane) (signed b ν)
  let f := fun u => N (furtherTemporalFrequency b u)
  have hν : |signed b ν|<a := by cases b <;> simpa [signed]
  have hne : signed b ν≠0 := by cases b <;> simpa [signed]
  have hc : ContinuousOn f (Icc a (a+1)) :=
    (analytic (ε plane) (C plane) (Q plane) (signed b ν)).continuousOn.comp
      (furtherTemporalFrequency_continuous b).continuousOn (fun _ hu =>
        high_domain (hν.trans_le hu.1) _ b)
  have h0 : 0 ≤ᵐ[volume.restrict (Icc a (a+1))] fun u => ‖f u‖ :=
    Eventually.of_forall fun _ => norm_nonneg _
  have hm : IntegrableOn (fun u => ‖f u‖) (Icc a (a+1)) := hc.norm.integrableOn_Icc
  by_contra! hle
  have hi : (∫ u in Icc a (a+1), ‖f u‖) = 0 :=
    le_antisymm hle (integral_nonneg_of_ae h0)
  have hzero := (integral_eq_zero_iff_of_nonneg_ae h0 hm).mp hi
  have heq := Measure.eqOn_Icc_of_ae_eq volume (by linarith : a ≠ a+1) hzero hc.norm continuousOn_const
  obtain ⟨u,hu,h⟩ := active ε C Q plane hQ hne b hν
  exact h (norm_eq_zero.mp (heq hu))

end UV.TemporalResidues
