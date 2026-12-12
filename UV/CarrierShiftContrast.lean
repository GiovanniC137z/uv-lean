import UV.CarrierWitnessTilt
import UV.CarrierHeatProbe
import UV.CarrierBumpConcentration
import UV.CarrierShiftAverage

/-! Reflection negativity by concentration of translated full-field probes.
The same-sign heat translates have diverging quartic action, and the
opposite-sign translates converge back to the unperturbed action.
This argument needs only the one-point Gaussian field modification.
It avoids conditioning on an entire time-zero distribution. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real Matrix
open scoped Topology ENNReal NNReal InnerProductSpace
namespace UV.CarrierTilt


def probeVector {m : ℝ} (hm : 0<m) (u : OSPositiveTimeTest) :=
  osBoundaryProbeVector hm (osMassiveLocal m u.probe)

def reflectedVector {m : ℝ} (hm : 0<m) (u : OSPositiveTimeTest) :=
  osBoundaryProbeVector hm (osReflectProbe (osMassiveLocal m u.probe))

theorem orthogonal_probes {m : ℝ} (hm : 0<m) (u : OSPositiveTimeTest) :
    ⟪probeVector hm u,reflectedVector hm u⟫_ℝ = 0 := by
  rw [real_inner_comm,probeVector,reflectedVector,osBoundaryProbeVector_reflected,
    u.reflectedBlock_zero hm _ ((osMassiveLocal_tsupport m _).trans u.probe_support)]
  rfl

theorem shift_contrast {μ : Measure Ω} (hμ : Free μ)
    {ρ : Measure OSFourSpace} [IsFiniteMeasure ρ] [NeZero ρ] {D : Set OSFourSpace}
    (hD : IsCompact D) (hs : ∀ᵐ x ∂ρ, x ∈ D)
    {m τ lam : ℝ} (hm : 0<m) (hτ : 0<τ) (hl : 0<lam)
    (Y : Ω → OSFourSpace → ℝ) (mY : Measurable (Function.uncurry Y))
    (hY : ∀ x, ∀ᵐ z ∂μ, Y z x = z (heatVector hm hτ x))
    (iY : ∀ᵐ z ∂μ, Integrable (fun x => Y z x ^ 4) ρ) :
    let K := shiftedWeight ρ lam Y 0
    let Z := fun h => ∫ z, K (translate h z) ∂μ
    ∃ u : OSPositiveTimeTest,
      let p := probeVector hm u
      let q := reflectedVector hm u
      Z (p+q) + Z (-(p+q)) - Z (p-q) - Z (-(p-q)) < 0 := by
  intro K Z
  haveI := free_probability hμ
  obtain ⟨hd,hsym,B,hB⟩ := density_data hτ
  obtain ⟨u,hu⟩ := concentrating_bumps (density τ) hd hsym D hD
  let p := fun n => probeVector hm (u n)
  let q := fun n => reflectedVector hm (u n)
  let H := heatVector hm hτ
  let v := fun n x => ⟪p n,H x⟫_ℝ
  let w := fun n x => ⟪q n,H x⟫_ℝ
  have hH := heatVector_continuous hm hτ
  have mv (n) : Measurable (v n) := (continuous_const.inner (𝕜:=ℝ) hH).measurable
  have mw (n) : Measurable (w n) := (continuous_const.inner (𝕜:=ℝ) hH).measurable
  have happrox (n : ℕ) : ∀ᵐ x ∂ρ, |v n x-((n:ℝ)+1)*density τ x| ≤ 1/((n:ℝ)+1) ∧
      |w n x-((n:ℝ)+1)*density τ x| ≤ 1/((n:ℝ)+1) := by
    filter_upwards [hs] with x hx
    unfold v w p q H probeVector reflectedVector
    rw [heatVector_pair,heatVector_reflected]
    exact hu n x hx
  have htranslate (a : V) (g : OSFourSpace → ℝ)
      (hg : ∀ x, ⟪a,H x⟫_ℝ = g x) :
      Z a = ∫ z, shiftedWeight ρ lam Y g z ∂μ := by
    apply integral_congr_ae
    filter_upwards [translated_field hμ (ρ:=ρ) mY hH hY a] with z hz
    change shiftedWeight ρ lam Y 0 (translate a z) = _
    unfold shiftedWeight
    congr 2
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    rw [Pi.zero_apply,add_zero,hx]
    exact congrArg (fun r => (Y z x+r)^4) (hg x)
  have hlim (a : ℝ) (ha : |a| = 1) :
      Tendsto (fun n => Z (a • (p n+q n))) atTop (𝓝 0) ∧
      Tendsto (fun n => Z (a • (p n-q n))) atTop (𝓝 (∫ z, K z ∂μ)) := by
    have h := quartic_average_limits hd.measurable (ae_of_all _ hB)
      mY iY mv mw happrox hl ha
    constructor
    · apply h.1.congr
      intro n
      symm
      exact htranslate _ _ (by intro x; rw [real_inner_smul_left,inner_add_left])
    · apply h.2.congr
      intro n
      symm
      exact htranslate _ _ (by intro x; rw [real_inner_smul_left,inner_sub_left])
  have h₁ := hlim 1 (by norm_num)
  have h₂ := hlim (-1) (by norm_num)
  simp only [one_smul,neg_one_smul] at h₁ h₂
  have hpos : 0 < ∫ z, K z ∂μ := shiftedWeight_average_pos mY measurable_const hl
  have hlt : 0+0-(∫ z,K z ∂μ)-(∫ z,K z ∂μ) < 0 := by linarith
  obtain ⟨n,hn⟩ := (((h₁.1.add h₂.1).sub h₁.2).sub h₂.2).eventually (gt_mem_nhds hlt) |>.exists
  exact ⟨u n,hn⟩

theorem negative_cylinder {μ : Measure Ω} (hμ : Free μ)
    {ρ : Measure OSFourSpace} [IsFiniteMeasure ρ] [NeZero ρ] {D : Set OSFourSpace}
    (hD : IsCompact D) (hs : ∀ᵐ x ∂ρ, x ∈ D)
    {m τ lam : ℝ} (hm : 0<m) (hτ : 0<τ) (hl : 0<lam)
    (Y : Ω → OSFourSpace → ℝ) (mY : Measurable (Function.uncurry Y))
    (hY : ∀ x, ∀ᵐ z ∂μ, Y z x = z (heatVector hm hτ x))
    (iY : ∀ᵐ z ∂μ, Integrable (fun x => Y z x ^ 4) ρ) :
    ∃ (u : OSPositiveTimeTest) (g : ℝ → ℝ), Measurable g ∧ (∃ C : ℝ, ∀ x, |g x| ≤ C) ∧
      (∫ z, g (z (probeVector hm u))*g (z (reflectedVector hm u))*shiftedWeight ρ lam Y 0 z ∂μ) < 0 := by
  obtain ⟨u,hu⟩ := shift_contrast hμ hD hs hm hτ hl Y mY hY iY
  exact ⟨u,bounded_negative_test hμ _ _ (orthogonal_probes hm u) _
    (shiftedWeight_measurable mY measurable_const lam)
    (fun z => (Real.norm_eq_abs _).symm.trans_le (shiftedWeight_norm_le_one hl z)) hu⟩

end UV.CarrierTilt
