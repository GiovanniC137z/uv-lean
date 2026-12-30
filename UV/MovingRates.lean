import UV.HeatLinkDepthCompetition

/-! Rescale the radial variable to transport the critical and subcritical limits to every positive lapse coefficient. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
namespace UV.MovingCollar
variable {f F g ψ η : ℝ → ℝ} {h q E M K c b x r : ℝ}


variable {u χ : ℝ → ℝ} {d : ℝ}

open UV.HeatLinkDeterminant
variable {m κ α C : ℝ} {w : ℝ → ℝ} {B : NormalReciprocalBasis}


theorem radial_rates (B : NormalReciprocalBasis) (hm : 0<m) (hk : 0<κ) (ha : 0<α) :
    let f := fun r : ℝ => r^3*radialVacuumLog B m κ (r^α)
    (2*α<3 → Tendsto f (𝓝[>] 0) (𝓝 0)) ∧ (3≤2*α → Tendsto f (𝓝[>] 0) atTop) := by
  let K := κ^(1/α)
  have hK := rpow_pos_of_pos hk (1/α)
  change 0<K at hK
  have ht : Tendsto (fun r : ℝ => K*r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    exact ⟨by simpa using hid.const_mul K,
      (show ∀ᶠ r in 𝓝[>] (0:ℝ),0<r from self_mem_nhdsWithin).mono fun _ h => mul_pos hK h⟩
  have hKA : K^α=κ := by
    unfold K
    rw [←rpow_mul hk.le,div_mul_cancel₀ _ ha.ne',rpow_one]
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ),
      (K^3)⁻¹*((K*r)^(3:ℝ)*powerLog B m α (K*r))=r^3*radialVacuumLog B m κ (r^α) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0<r)
    rw [show (3:ℝ)=↑(3:ℕ) by norm_num,rpow_natCast,mul_pow,powerLog,mul_rpow hK.le hr.le,hKA,
      radialVacuumLog,radialVacuumLog,one_mul]
    field_simp
  constructor
  · intro h
    have H := ((power_log_subcritical B hm ha h).comp ht).const_mul (K^3)⁻¹
    rw [mul_zero] at H
    exact H.congr' he
  intro h
  exact (((power_log_critical_or_above B hm ha h).comp ht).const_mul_atTop
    (by positivity : 0<(K^3)⁻¹)).congr' he

end UV.MovingCollar
