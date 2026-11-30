import UV.ThermalPairCAR
import UV.ContinueWilsonKernelOperator

/-! Fourier projection of the Hilbert-valued matter-current row in the magnetic
form. The spatial modes need only be orthonormal: the transverse standing
modes can omit the harmonic and longitudinal modes. -/
noncomputable section
namespace UV.ThermalPair
open MeasureTheory Real
open scoped ENNReal ComplexConjugate ComplexInnerProductSpace

variable {X H ι κ : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def currentMode (u : Lp ℂ 2 μ) (f : X → H) := ∫ x, conj (u x) • f x ∂μ

omit [CompleteSpace H] in
private theorem basis_squares (b : HilbertBasis κ ℂ H) (v : H) :
    (∑' j, ENNReal.ofReal (‖⟪b j,v⟫‖^2)) = ENNReal.ofReal (‖v‖^2) := by
  have h : HasSum (fun j => ‖⟪b j,v⟫‖^2) (‖v‖^2) := by
    simpa only [b.repr_apply_apply,ENNReal.toReal_ofNat,rpow_two,LinearIsometryEquiv.norm_map] using
      lp.hasSum_norm (show 0<(2:ℝ≥0∞).toReal by norm_num) (b.repr v)
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg _) h.summable,h.tsum_eq]

/-- Bessel's bound for the actual vector Fourier coefficients, including a
countably infinite matter Hilbert space and an incomplete spatial mode family. -/
theorem current_mode_budget [Countable κ] (b : HilbertBasis κ ℂ H)
    (u : ι → Lp ℂ 2 μ) (hu : Orthonormal ℂ u) (f : X → H) (hf : MemLp f 2 μ) :
    (∑' i, ENNReal.ofReal (‖currentMode (u i) f‖^2)) ≤ ∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂μ := by
  let F (j : κ) := (hf.const_inner (𝕜 := ℂ) (b j)).toLp (fun x => ⟪b j,f x⟫)
  have aeF (j : κ) : (F j : X → ℂ) =ᵐ[μ] fun x => ⟪b j,f x⟫ := MemLp.coeFn_toLp _
  have pair (i j) : ⟪b j,currentMode (u i) f⟫ = ⟪u i,F j⟫ := by
    have ig : Integrable (fun x => conj ((u i) x) • f x) μ :=
      memLp_one_iff_integrable.mp (hf.smul ((Lp.memLp (u i)).star))
    rw [currentMode,← integral_inner ig (b j),L2.inner_def]
    apply integral_congr_ae
    filter_upwards [aeF j] with x hx
    simp only [hx,inner_smul_right,RCLike.inner_apply]
    exact mul_comm ..
  have bessel (j) : (∑' i, ENNReal.ofReal (‖⟪u i,F j⟫‖^2)) ≤ ENNReal.ofReal (‖F j‖^2) := by
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hu.inner_products_summable (F j))]
    exact ENNReal.ofReal_le_ofReal (hu.tsum_inner_products_le (F j))
  calc
    _ = ∑' i, ∑' j, ENNReal.ofReal (‖⟪u i,F j⟫‖^2) := by
      apply tsum_congr; intro i
      rw [←basis_squares b]; simp only [pair]
    _ = ∑' j, ∑' i, ENNReal.ofReal (‖⟪u i,F j⟫‖^2) := ENNReal.tsum_comm
    _ ≤ ∑' j, ENNReal.ofReal (‖F j‖^2) := ENNReal.tsum_le_tsum bessel
    _ = ∫⁻ x, ∑' j, ENNReal.ofReal (‖(F j) x‖^2) ∂μ := by
      simp only [UV.SectorPlane.WilsonKernel.l2_norm_square_lintegral]
      rw [lintegral_tsum (fun j => ((Lp.aestronglyMeasurable (F j)).norm.aemeasurable.pow_const 2).ennreal_ofReal)]
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_all_iff.mpr aeF] with x hx
      simpa only [hx] using basis_squares b (f x)

/-- A uniform pointwise current bound on the finite box bounds all projected
mode rows simultaneously, including the explicit spatial volume. -/
theorem finite_box_current [Countable κ] [IsFiniteMeasure μ] (b : HilbertBasis κ ℂ H)
    (u : ι → Lp ℂ 2 μ) (hu : Orthonormal ℂ u) (f : X → H) (hf : MemLp f 2 μ)
    {M : ℝ} (hM : 0≤M) (h : ∀ᵐ x ∂μ, ‖f x‖^2≤M) :
    Summable (fun i => ‖currentMode (u i) f‖^2) ∧
      (∑' i, ‖currentMode (u i) f‖^2) ≤ μ.real Set.univ*M := by
  let s := fun i => ‖currentMode (u i) f‖^2
  have bound : (∑' i, ENNReal.ofReal (s i)) ≤ ENNReal.ofReal (μ.real Set.univ*M) := by
    apply (current_mode_budget b u hu f hf).trans
    calc
      _ ≤ ∫⁻ _, ENNReal.ofReal M ∂μ := lintegral_mono_ae (h.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)
      _ = _ := by rw [lintegral_const,ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal,mul_comm]
  have hs := ENNReal.summable_toReal (bound.trans_lt ENNReal.ofReal_lt_top).ne
  have hs' : Summable s := hs.congr (fun i => ENNReal.toReal_ofReal (sq_nonneg _))
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) hs'] at bound
  exact ⟨hs',(ENNReal.ofReal_le_ofReal_iff (mul_nonneg measureReal_nonneg hM)).mp bound⟩

open UV.SectorPlane ContinuousLinearMap

/-- Magnetic lower form bound on a unit vector, with the actual pair current
and its Bochner Fourier projections. X may include both position and the
spatial vector-component label; the total mass then includes the component
multiplicity. Real orthonormal transverse modes are included. -/
theorem projected_car_form [Countable κ] [IsFiniteMeasure μ] (basis : HilbertBasis κ ℂ H)
    (u : ι → Lp ℂ 2 μ) (hu : Orthonormal ℂ u) {d V η : ℝ}
    (hd : 0<d) (hV : 0<V) (hη : 0<η) :
    ∃ C : ℝ, 0≤C ∧ ∀ r∈Set.Ioc (0:ℝ) 1, ∀ (ψ : H), ‖ψ‖=1 →
      ∀ (dir : X → UnitVector ChargeSpatialMomentum) (B D : X → Fin 2 → H →L[ℂ] H),
      (∀ x a, ((B x a).adjoint.comp (B x a) + (B x a).comp (B x a).adjoint) =
        (heatCAR d V η r:ℂ) • ContinuousLinearMap.id ℂ H) →
      (∀ x a, ((D x a).adjoint.comp (D x a) + (D x a).comp (D x a).adjoint) =
        (heatCAR d V η r:ℂ) • ContinuousLinearMap.id ℂ H) →
      let J := fun x => pairCreation (dir x) (B x) (D x)
      let f := fun x => (J x + (J x).adjoint) ψ
      AEStronglyMeasurable f μ →
      ∀ (k : ι → ℝ) (a : ι → H) (g : ℝ), (∀ i, 0≤k i) →
      Summable (fun i => k i*‖a i‖^2) →
      let W := fun i => sqrt 2*g*exp (-r*k i)*sqrt (k i)*
        (⟪a i,currentMode (u i) f⟫).re
      Summable (fun i => |W i|) ∧
        (∑' i,k i*‖a i‖^2)/2 - g^2*μ.real Set.univ*C/r^3 ≤
          (∑' i,k i*‖a i‖^2) + ∑' i,W i := by
  obtain ⟨C,hC,budget⟩ := heat_car_current_budget (H := H) hd hV hη
  refine ⟨C,hC,?_⟩
  intro r hr ψ hψ dir B D hB hD J f hmeas k a g hk ha W
  have hM : 0≤C/r^3 := div_nonneg hC (pow_nonneg hr.1.le 3)
  have bound (x : X) : ‖f x‖^2 ≤ C/r^3 := by
    have z := (ContinuousLinearMap.le_opNorm (J x+(J x).adjoint) ψ)
    rw [hψ,mul_one] at z
    exact (pow_le_pow_left₀ (norm_nonneg _) z 2).trans (budget r hr (dir x) (B x) (D x) (hB x) (hD x))
  have hmem : MemLp f 2 μ := MemLp.of_bound hmeas (sqrt (C/r^3)) (ae_of_all _ fun x =>
    (le_sqrt (norm_nonneg _) hM).mpr (bound x))
  obtain ⟨hs,cap⟩ := finite_box_current basis u hu f hmem hM (ae_of_all _ bound)
  obtain ⟨absSum,cost⟩ := magnetic_form_bound hr.1.le g k hk a (fun i => currentMode (u i) f) ha hs
  refine ⟨absSum,?_⟩
  have neg := (abs_le.mp cost).1
  change -((∑' i, k i*‖a i‖^2)/2+g^2*(∑' i,‖currentMode (u i) f‖^2)) ≤ ∑' i, W i at neg
  have total : g^2*(∑' i,‖currentMode (u i) f‖^2) ≤ g^2*μ.real Set.univ*C/r^3 :=
    (mul_le_mul_of_nonneg_left cap (sq_nonneg g)).trans_eq (by ring)
  linarith only [neg,total]

end UV.ThermalPair
