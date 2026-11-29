import UV.ContinueWilsonVisitSource

/-! The first charged trace has a uniform improper heat limit on the
entire displacement interval and a real bounded value for paired unit
Wilson phases. The estimate concerns the normalized compact torus. -/

noncomputable section
open MeasureTheory Real Set Filter Finset
open scoped Topology ComplexConjugate
open UV.ExtendCurvaturePotential UV.ContinueNormalHolonomy
namespace UV

def wilsonHeatCutoff (η h : ℝ) : ℝ :=
  ∫ t in Ioi η, t*exp (-t)*wilsonAxisHeat t h

theorem wilson_cutoff_trace_error {η h : ℝ} (hη : 0≤η) (hη₁ : η≤1) (hh : h∈Icc (1:ℝ) 2) :
    |wilsonDisplacedKernel h - wilsonHeatCutoff η h| ≤ 8*π^2*(normalTheta 1 0)^4*η := by
  let f := fun t : ℝ => t*exp (-t)*wilsonAxisHeat t h
  have hi : IntegrableOn f (Ioi 0) := wilson_displaced_integrable hh
  have h₁ : IntegrableOn f (Ioc 0 η) := hi.mono_set (fun _ ht => ht.1)
  have h₂ : IntegrableOn f (Ioi η) := hi.mono_set (Ioi_subset_Ioi hη)
  have hun : Ioc 0 η ∪ Ioi η = Ioi (0:ℝ) := by ext t; simp only [Set.mem_union,Set.mem_Ioc,Set.mem_Ioi]; grind
  have he : wilsonDisplacedKernel h - wilsonHeatCutoff η h = ∫ t in Ioc 0 η, f t := by
    change (∫ t in Ioi 0, f t) - (∫ t in Ioi η, f t) = _
    have hd : Disjoint (Ioc (0:ℝ) η) (Ioi η) := Set.disjoint_left.mpr fun t ht h => (not_lt_of_ge ht.2) h
    rw [←hun,setIntegral_union hd measurableSet_Ioi h₁ h₂]
    ring
  have hn : 0≤∫ t in Ioc (0:ℝ) η, f t := setIntegral_nonneg measurableSet_Ioc fun t ht =>
    ((mul_pos (mul_pos ht.1 (exp_pos _)) (wilson_axis_heat_pos ht.1 h)).le)
  rw [he,abs_of_nonneg hn]
  let C := 8*π^2*(normalTheta 1 0)^4
  have hc (t : ℝ) (ht : t∈Ioc 0 η) : f t≤C := wilson_axis_short_heat_integrand ht.1 (ht.2.trans hη₁) hh
  have hle := integral_mono_ae (f := f) (g := fun _ => C) h₁ (integrableOn_const (by simp)) ((ae_restrict_mem measurableSet_Ioc).mono hc)
  change _ ≤ C*η
  rw [mul_comm C η]
  simpa only [setIntegral_const,measureReal_def,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hη,smul_eq_mul] using hle

/-- Spin-traced first weight with the free inverse prefactor. -/
def wilsonFirstWeight (m w : ℝ) (h : Fin 4 → ℝ) (F : Fin 4 → Bool → Torus → ℂ) : ℂ :=
  ∑ j, ((-2*w*wilsonDisplacedKernel (h j)/(m+4*w):ℝ):ℂ) *
    ((∫ x, F j true x ∂normalizedTorusVolume) + ∫ x, F j false x ∂normalizedTorusVolume)

theorem wilson_first_weight_from_heat (m w : ℝ) (h : Fin 4 → ℝ) (F : Fin 4 → Bool → Torus → ℂ) :
    let s := fun b : Bool => if b then (1:ℝ) else -1
    (∑ j, ∑ b : Bool, ((m+4*w : ℝ):ℂ)⁻¹ * (wilsonVisitSpin j (s b) (h j) w).trace *
      ∫ t in Ioi (0:ℝ), (t*exp (-t):ℝ)*wilsonShiftedHeatTrace t (F j b) j (s b*h j)) =
      wilsonFirstWeight m w h F := by
  intro s
  rw [wilson_first_trace_orientations m w h F]
  unfold wilsonFirstWeight
  apply sum_congr rfl
  intro j _
  simp only [Fintype.sum_bool,wilson_visit_spin_trace,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_neg,Complex.ofReal_ofNat]
  ring

private instance visit_torus_invariant : normalizedTorusVolume.IsAddRightInvariant := by
  unfold normalizedTorusVolume
  infer_instance

/-- Reversing a hop translates the conjugate Wilson phase. Both
orientations have the same real scalar spin trace. -/
theorem wilson_first_weight_real (m w : ℝ) (h : Fin 4 → ℝ) (F : Fin 4 → Bool → Torus → ℂ)
    (hrev : ∀ j x, F j false x = conj (F j true (x-wilsonAxisDisplacement j (h j)))) :
    conj (wilsonFirstWeight m w h F) = wilsonFirstWeight m w h F := by
  have he (j) : (∫ x, F j false x ∂normalizedTorusVolume) = conj (∫ x, F j true x ∂normalizedTorusVolume) := by
    simp_rw [hrev,sub_eq_add_neg,integral_conj,integral_add_right_eq_self]
  simp only [wilsonFirstWeight,he,map_sum,map_mul,map_add,Complex.conj_ofReal,starRingEnd_self_apply,add_comm]

theorem wilson_first_weight_uniform (m w : ℝ) :
    ∃ C : ℝ, ∀ (h : Fin 4 → ℝ), (∀ j, h j∈Icc (1:ℝ) 2) →
      ∀ F : Fin 4 → Bool → Torus → ℂ, (∀ j b x, ‖F j b x‖ ≤ 1) → ‖wilsonFirstWeight m w h F‖ ≤ C := by
  obtain ⟨K,hK⟩ := wilson_displaced_bounded
  let C := |-2*w/(m+4*w)| * K
  have hc : 0≤C := mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans (hK 1 ⟨le_rfl,by norm_num⟩))
  refine ⟨4*(C*2),?_⟩
  intro h hh F hF
  have hI (j b) : ‖∫ x, F j b x ∂normalizedTorusVolume‖ ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (μ := normalizedTorusVolume) (ae_of_all _ (hF j b))
  unfold wilsonFirstWeight
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin 4, C*2 := by
      apply sum_le_sum
      intro j _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,show -2*w*wilsonDisplacedKernel (h j)/(m+4*w) =
        (-2*w/(m+4*w))*wilsonDisplacedKernel (h j) by ring,abs_mul]
      apply mul_le_mul _ ((norm_add_le _ _).trans (by linarith [hI j true,hI j false])) (norm_nonneg _) hc
      exact mul_le_mul_of_nonneg_left (hK _ (hh j)) (abs_nonneg _)
    _ = _ := by simp

end UV
