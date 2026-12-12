import UV.OpticalAnnulusGrid

/-! Annular confinement for the prepared, continuous radial law.
The finite grids are the exact stationary grids in reversed time. -/
noncomputable section
namespace UV.OpticalPairVolume.Annuli
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
variable {T : ℝ}

private def back (r : RadialHistory T) (t : ℝ) := r.val (T-t)

private theorem samples (hT : 0<T) (δ : ℝ) (n : ℕ) :
    (neutralContinuousRadialLaw hT) (sampledEvent back T δ (2^n)) =
      (neutralDyadicGrid T n) (confined δ (2^n)) := by
  let U := {z : Fin (2^n+1) → ℝ | ∀ i, z i∈Icc δ (2*δ)}
  have mU : MeasurableSet U := by
    rw [show U = ⋂ i, (fun z : Fin (2^n+1) → ℝ => z i) ⁻¹' Icc δ (2*δ) by ext; simp [U]]
    exact MeasurableSet.iInter fun _ => measurableSet_Icc.preimage (measurable_pi_apply _)
  let read := fun r : RadialHistory T => fun i : Fin (2^n+1) => r.val (T-T*(i.val:ℝ)/(2:ℝ)^n)
  have m : Measurable read := measurable_pi_lambda _ fun i =>
    ((continuous_eval_const _).comp continuous_subtype_val).measurable
  let nodes := fun p : NeutralGrid => fun i : Fin (2^n+1) => p i
  have mc : Measurable nodes := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have a : sampledEvent back T δ (2^n) = read ⁻¹' U := by
    ext r
    change (∀ j : ℕ, j ≤ 2^n → r.val (T-T*j/((↑(2^n:ℕ)):ℝ))∈Icc δ (2*δ)) ↔
      ∀ i : Fin (2^n+1), read r i ∈ Icc δ (2*δ)
    push_cast
    exact ⟨fun h i => h i.val (by omega),fun h j hj => h ⟨j,by omega⟩⟩
  have b : confined δ (2^n) = nodes ⁻¹' U := by
    ext p
    exact ⟨fun h i => h i.val (by omega),fun h j hj => h ⟨j,by omega⟩⟩
  rw [a,b,←Measure.map_apply m mU,←Measure.map_apply mc mU]
  exact congrArg (fun μ => μ U) (neutral_continuous_radial_grid hT n)

theorem annulus_mass (hT : 0<T) :
    ∃ ρ b C : ℝ, 0<ρ ∧ 0<b ∧ 0<C ∧ ∀ δ : ℝ, 0<δ → δ≤ρ →
      b*δ^5*exp (-C/δ^2) ≤ (neutralContinuousRadialLaw hT).real (annularHistory T δ) := by
  letI := neutral_continuous_radial_probability hT
  obtain ⟨ρ,b,D,hr,hb,hD,data⟩ := annulus_trial
  refine ⟨ρ,b,D*T,hr,hb,mul_pos hD hT,?_⟩
  intro δ hd hu
  obtain ⟨u,x,hx,hv,hs⟩ := data δ hd hu
  have hlim : Tendsto (fun n : ℕ => T / (2:ℝ)^n) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)),
      .of_forall fun n => (show 0<T/(2:ℝ)^n by positivity)⟩
  have me (t : ℝ) : Measurable (fun r : RadialHistory T => back r t) :=
    ((continuous_eval_const _).comp continuous_subtype_val).measurable
  have con (r : RadialHistory T) : ContinuousOn (back r) (Icc 0 T) :=
    (r.val.continuous.comp (continuous_const.sub continuous_id)).continuousOn
  have eq : confinedEvent back T δ = annularHistory T δ := by
    ext r
    constructor
    · intro k t ht
      have q := k (T-t) ⟨sub_nonneg.mpr ht.2,sub_le_self T ht.1⟩
      simpa only [back,sub_sub_cancel] using q
    · intro k t ht
      exact k (T-t) ⟨sub_nonneg.mpr ht.2,sub_le_self T ht.1⟩
  have lim := (sampled_mass_limit (neutralContinuousRadialLaw hT) me hT con δ).2
  rw [eq] at lim
  have hp : Tendsto (fun n : ℕ => (2:ℕ)^n) atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.lt_two_pow_self (n:=n)).le) tendsto_id
  apply ge_of_tendsto (lim.comp hp)
  filter_upwards [hlim.eventually hs] with n hn
  change _ ≤ (neutralContinuousRadialLaw hT).real (sampledEvent back T δ (2^n))
  rw [measureReal_def,samples]
  have hh : 0<T/(2:ℝ)^n := by positivity
  have hl := lower_from_trial hh n u hx D hn
  rw [hv,show (2:ℝ)^n*(-D*(T/2^n)/δ^2) = -(D*T)/δ^2 by field_simp,
    mul_comm] at hl
  exact hl

/-- All measure hypotheses of the volume law are discharged here for the
stationary neutral preparation, including the critical Hardy exponential. -/
theorem prepared_volume_law {m κ α v : ℝ} (hm : 0<m) (hT : 0<T) (hk : 0<κ)
    (ha : 0<α) (hv : v≠0) (d : ℕ) (hs : (3+(d:ℝ))*α/2 < 2) :
    let μ := neutralContinuousRadialLaw hT
    let F := fun L => pathVacuum m T v κ α L d
    let Z := fun L => ∫ r, F L r ∂μ
    let power := 2/(2-((3+(d:ℝ))*α/2))
    (∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ L : ℝ in atTop,
      b*(L^3)^power ≤ log (Z L) ∧ log (Z L) ≤ B*(L^3)^power) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun L => (∫ r in aboveRadius T ε, F L r ∂μ)/Z L) atTop (𝓝 0) := by
  letI := neutral_continuous_radial_probability hT
  obtain ⟨ρ,b,C,hr,hb,_,mass⟩ := annulus_mass hT
  exact optical_volume_law hm hT hk ha (by norm_num : (0:ℝ)<2) hv d hs _
    (neutral_continuous_radial_wall hT) (UV.SeamAngular.seam_neutral_hardy_exponential hT) hr hb mass

end UV.OpticalPairVolume.Annuli
