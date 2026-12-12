import UV.CuspFinishDepth

/-! Identification at nonzero Matsubara frequencies. Static
subtractions, even when depth dependent, cancel before mixing. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction.Cube
open Real Set MeasureTheory MeasureTheory.Measure UV.SectorPlane
open scoped ComplexInnerProductSpace ENNReal

def modeCoefficient {d : ℝ} (hd : 0<d) (m β : ℝ) (i : MaxwellMode) (c : SpectrumCode)
    (s : ℝ) (n : ℤ) :=
  connectedThermalCoefficient β (codeTrace β c) (level c) (modeEntry hd m i c) s n

theorem code_connected {L κ m β D g : ℝ} {hL : 0<L} {hκ : 0<κ} {r : Depth} {c : SpectrumCode}
    (hm : 0<m) (hβ : 0<β) (form : SharpComparison hL hκ m D)
    (hc : validSpectrum hL hκ m g r c) (i : MaxwellMode) (s : ℝ) (n : ℤ) (hn : n≠0) :
    modeCoefficient (lattice_pos hL) m β i c s n =
      energyResolvent (modeSpectrum (lattice_pos hL) m β i c) (((2*π/β)*(n:ℝ))^2) := by
  let d := lattice hL
  have hd := lattice_pos hL
  obtain ⟨b,hb⟩ := hc.1
  let V := fun j => liftDomain d m (c j).1
  let X := fun j => formPosition hd i (V j)
  have v (j) : (V j).val=b j := hb j
  have herm (j l) : ‖⟪b l,X j⟫‖=‖⟪b j,X l⟫‖ := by
    have h := (form_quadratures_symmetric hd i (V j) (V l)).1
    rw [v,v] at h
    exact (norm_inner_symm _ _).trans (congrArg (fun z : ℂ => ‖z‖) h)
  let E := level c
  let C := D*g^2/(r:ℝ)^3+1
  have gr (j) : graphSize d (b j)^2 ≤ 2*(E j+C) := by
    have sf := (shifted_diagonal_unshifted_form (physicalFreeEnergy d m)
      (physical_nonnegative d m) zero_lt_one (c j).1).1
    have hv : physicalFreeResolvent d m zero_lt_one (c j).1=b j := hb j
    rw [hv] at sf
    have sg : Summable (fun z => photonEnergy d z*‖b j z‖^2) := v j ▸ (V j).property
    have en := sg.tsum_le_tsum (fun z => mul_le_mul_of_nonneg_right (photon_le_physical d m z) (sq_nonneg _)) sf
    have nn : 0≤∑' z,photonEnergy d z*‖b j z‖^2 :=
      tsum_nonneg fun _ => mul_nonneg (photonEnergy_nonnegative ..) (sq_nonneg _)
    rw [graphSize,sq_sqrt (add_nonneg nn (sq_nonneg _)),b.orthonormal.norm_eq_one,one_pow]
    dsimp [E,C]
    linarith only [en,(code_lower form hc b hb j).2.2]
  have lo (j) : 0≤E j+C := by linarith only [gr j,sq_nonneg (graphSize d (b j))]
  have sz := (shifted_gibbs_moment hβ E lo (code_trace hm (half_pos hβ) form hc).1).2
  let Z := codeTrace β c
  have hZ : 0<Z := (code_trace hm hβ form hc).2.2.1
  let p := fun j => exp (-β*E j)/Z
  have p0 (j) : 0≤p j := (div_pos (exp_pos _) hZ).le
  obtain ⟨B,hB,bound⟩ := form_quadratures_bounds hd i
  have sx : Summable (fun j => p j*‖X j‖^2) := by
    have sm : Summable (fun j => p j*(B^2*(2*(E j+C)))) :=
      ((sz.div_const Z).mul_left (B^2*2)).congr fun j => by dsimp [p]; ring
    apply sm.of_nonneg_of_le (fun j => mul_nonneg (p0 j) (sq_nonneg _))
    intro j
    apply mul_le_mul_of_nonneg_left _ (p0 j)
    have u := (bound (V j)).1
    rw [v] at u
    apply (pow_le_pow_left₀ (norm_nonneg _) u 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (gr j) (sq_nonneg _)
  have row (j) : HasSum (fun l => p j*‖⟪b j,X l⟫‖^2) (p j*‖X j‖^2) := by
    apply ((core_parseval_squares (LinearIsometry.id : MatterOccupation →ₗᵢ[ℂ] MatterOccupation)
      b b (by simp) (X j)).mul_left (p j)).congr_fun
    intro l
    rw [herm j l]
  have sm : Summable (fun z : ℕ×ℕ => p z.1*‖⟪b z.1,X z.2⟫‖^2) := by
    apply (summable_prod_of_nonneg (fun z => mul_nonneg (p0 _) (sq_nonneg _))).mpr
    exact ⟨fun j => (row j).summable,sx.congr (fun j => (row j).tsum_eq.symm)⟩
  have xeq : modeEntry hd m i c = fun j l => ⟪b j,X l⟫ :=
    funext fun j => funext fun l => by unfold modeEntry; rw [hb]
  unfold modeCoefficient modeSpectrum
  rw [xeq]
  exact (connected_lehmann_transform_int hβ hZ E _ herm sm s n hn).1

/-- A bounded positive-frequency test function commutes with mixing,
with an integrability statement for the outer integral. -/
theorem WeightLaws.resolvent_bind {k x : ℝ} (hx : 0<x) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (ρ : ℝ → Measure ℝ) (hρ : AEMeasurable ρ ν) (h : ∀ᵐ r ∂ν, WeightLaws k (ρ r)) :
    Integrable (fun r => energyResolvent (ρ r) x) ν ∧
    (∫ r, energyResolvent (ρ r) x ∂ν) = energyResolvent (ν.bind ρ) x := by
  let f := fun s : ℝ => ENNReal.ofReal ((x+s)⁻¹)
  let F := fun r => ∫⁻ s,f s ∂ρ r
  have mf : Measurable f := (measurable_const.add measurable_id).inv.ennreal_ofReal
  have mF : AEMeasurable F ν := (measurable_lintegral mf).comp_aemeasurable hρ
  have bound : ∀ᵐ r ∂ν, F r ≤ ENNReal.ofReal x⁻¹ := by
    filter_upwards [h] with r hr
    letI : IsProbabilityMeasure (ρ r) := ⟨hr.2.1⟩
    calc
      F r ≤ ∫⁻ _ : ℝ, ENNReal.ofReal x⁻¹ ∂ρ r := by
        apply lintegral_mono_ae
        filter_upwards [hr.1] with s hs
        exact ENNReal.ofReal_le_ofReal (inv_anti₀ hx (le_add_of_nonneg_right hs.le))
      _ = _ := by simp
  have eq : (fun r => energyResolvent (ρ r) x) =ᵐ[ν] fun r => (F r).toReal := by
    filter_upwards [h] with r hr
    exact integral_eq_lintegral_of_nonneg_ae
      (hr.1.mono fun _ hs => (inv_pos.mpr (add_pos hx hs)).le)
      (measurable_const.add measurable_id).inv.aestronglyMeasurable
  have hi : Integrable (fun r => (F r).toReal) ν := by
    apply (integrable_const (μ:=ν) x⁻¹).mono' mF.ennreal_toReal.aestronglyMeasurable
    filter_upwards [bound] with r hr
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hr).trans_eq
      (ENNReal.toReal_ofReal (inv_nonneg.mpr hx.le))
  have pos : ∀ᵐ s ∂ν.bind ρ, 0<s := by
    rw [ae_iff,bind_apply (show MeasurableSet {s : ℝ | ¬0<s} from measurableSet_Ioi.compl) hρ]
    exact (lintegral_congr_ae (h.mono fun _ hr => ae_iff.mp hr.1)).trans (by simp)
  refine ⟨hi.congr eq.symm,?_⟩
  rw [integral_congr_ae eq,integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)) hi.aestronglyMeasurable]
  unfold energyResolvent
  rw [integral_eq_lintegral_of_nonneg_ae (pos.mono fun _ hs => (inv_pos.mpr (add_pos hx hs)).le)
    (measurable_const.add measurable_id).inv.aestronglyMeasurable,
    lintegral_bind (f:=f) hρ mf.aemeasurable]
  apply congrArg ENNReal.toReal
  exact lintegral_congr_ae (bound.mono fun _ hr => ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hr))

end UV.ThermalPair.Smeared.Interaction.Cube
