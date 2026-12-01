import UV.MovingDepthCost
import Mathlib.MeasureTheory.Integral.Prod

/-! The endpoint change of measure in the moving-sector boundary-state
corollary. The transition-density estimate is an explicit input. -/
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal ComplexConjugate
namespace UV.MovingChargedDepth

/-- The positive ground-state transform cancels its two endpoint powers in
the L² norm, including for equivalence classes with arbitrary representatives. -/
theorem ground_endpoint_norm {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {u : X → ℝ} (hu : AEMeasurable u μ) (hp : ∀ᵐ x ∂μ, 0 < u x)
    (v : X → ℂ) (hv : MemLp v 2 μ) :
    let πu := μ.withDensity (fun x => ENNReal.ofReal (u x^2))
    let f := fun x => v x/(u x : ℂ)
    MemLp f 2 πu ∧ (∫ x, ‖f x‖^2 ∂πu) = ∫ x, ‖v x‖^2 ∂μ := by
  intro πu f
  let D := fun x => ENNReal.ofReal (u x^2)
  have hm : AEMeasurable D μ := (hu.pow_const 2).ennreal_ofReal
  have hfinite : ∀ᵐ x ∂μ, D x < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have eqn : (fun x => (D x).toReal • ‖f x‖^2) =ᵐ[μ] fun x => ‖v x‖^2 := by
    filter_upwards [hp] with x hx
    simp only [D,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,f,norm_div,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hx,div_pow]
    field_simp
  have hf : AEStronglyMeasurable f πu := (hv.aestronglyMeasurable.mul
    (Complex.continuous_ofReal.measurable.comp_aemeasurable hu).inv.aestronglyMeasurable).congr
      (ae_of_all _ fun _ => (div_eq_mul_inv ..).symm) |>.mono_ac (withDensity_absolutelyContinuous _ _)
  constructor
  · apply (memLp_two_iff_integrable_sq_norm hf).mpr
    apply (integrable_withDensity_iff_integrable_smul₀' hm hfinite).mpr
    exact ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv).congr eqn.symm
  · exact (integral_withDensity_eq_integral_toReal_smul₀ hm hfinite _).trans (integral_congr_ae eqn)

/-- If the joint endpoint density belongs to L^(5/2) relative to π⊗π,
the paired radial boundary insertion has an actual L^(6/5) norm. The
displayed power estimate retains the dependence on both L² vectors and
the transition density. -/
theorem endpoint_pair_moment {X : Type*} [MeasurableSpace X] (πu : Measure X) [SFinite πu]
    (v w : X → ℂ) (hv : MemLp v 2 πu) (hw : MemLp w 2 πu)
    {k : X × X → ℝ} (hk : Measurable k) (hpos : ∀ z, 0 ≤ k z)
    (hkq : MemLp k (ENNReal.ofReal (5/2 : ℝ)) (πu.prod πu)) :
    let η := (πu.prod πu).withDensity (fun z => ENNReal.ofReal (k z))
    let E := fun z : X × X => v z.1 * conj (w z.2)
    MemLp E (ENNReal.ofReal (6/5 : ℝ)) η ∧
      (∫ z, ‖E z‖^(6/5 : ℝ) ∂η) ≤
        (∫ z, k z^(5/2 : ℝ) ∂πu.prod πu)^(2/5 : ℝ) *
        ((∫ x, ‖v x‖^2 ∂πu)*(∫ x, ‖w x‖^2 ∂πu))^(3/5 : ℝ) := by
  intro η E
  let μ := πu.prod πu
  let G := fun z => ‖E z‖^(6/5 : ℝ)
  have hE : AEStronglyMeasurable E μ := hv.aestronglyMeasurable.comp_fst.mul
    (Complex.continuous_conj.comp_aestronglyMeasurable hw.aestronglyMeasurable.comp_snd)
  have hG : AEStronglyMeasurable G μ := (hE.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have gp (z) : 0 ≤ G z := Real.rpow_nonneg (norm_nonneg _) _
  have powG (z : X × X) : G z^(5/3 : ℝ) = ‖v z.1‖^2*‖w z.2‖^2 := by
    change (‖E z‖^(6/5 : ℝ))^(5/3 : ℝ) = _
    rw [←Real.rpow_mul (norm_nonneg _)]
    norm_num [E,mul_pow]
  have hGq : MemLp G (ENNReal.ofReal (5/3 : ℝ)) μ := by
    apply (integrable_norm_rpow_iff hG (by norm_num) (by simp)).mp
    simp only [Real.norm_of_nonneg (gp _),ENNReal.toReal_ofReal (by norm_num : 0 ≤ (5/3 : ℝ)),powG]
    exact ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv).mul_prod
      ((memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw)
  have hpq : Real.HolderConjugate (5/2) (5/3) :=
    (Real.holderConjugate_iff_eq_conjExponent (by norm_num)).mpr (by norm_num)
  haveI := hpq.ennrealOfReal
  have dmeas := hk.ennreal_ofReal
  have df : ∀ᵐ z ∂μ, ENNReal.ofReal (k z) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  constructor
  · apply (integrable_norm_rpow_iff (hE.mono_ac (withDensity_absolutelyContinuous _ _))
      (by norm_num) (by simp)).mp
    apply (integrable_withDensity_iff_integrable_smul' dmeas df).mpr
    simpa only [ENNReal.toReal_ofReal (by norm_num : 0 ≤ (6/5 : ℝ)),ENNReal.toReal_ofReal (hpos _),
      smul_eq_mul,Pi.mul_apply,G] using hkq.integrable_mul hGq
  · rw [integral_withDensity_eq_integral_toReal_smul dmeas df]
    simp only [ENNReal.toReal_ofReal (hpos _),smul_eq_mul]
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all μ hpos) (ae_of_all μ gp) hkq hGq
    simp_rw [powG] at h
    rw [integral_prod_mul (μ := πu) (ν := πu) (fun x => ‖v x‖^2) (fun x => ‖w x‖^2)] at h
    convert h using 1
    norm_num [μ]

/-- With the stationary endpoint law specified, the sixth path moment
suffices to pair every radial L² boundary state with a graph majorant.
The estimate involves the Lebesgue L² norms of the original boundary
vectors, before division by the ground mode. -/
theorem radial_boundary_majorant {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1)) (hp : ∀ r ∈ Ioo 0 1, 0 < u r)
    (v w : ℝ → ℂ) (hv : MemLp v 2 (volume.restrict (Ioc 0 1)))
    (hw : MemLp w 2 (volume.restrict (Ioc 0 1)))
    {k : ℝ × ℝ → ℝ} (hk : Measurable k) (hkpos : ∀ z, 0 ≤ k z)
    (hkq : MemLp k (ENNReal.ofReal (5/2 : ℝ)) ((radialLaw u).prod (radialLaw u)))
    {Z : Ω → ℝ × ℝ} (hZ : MeasurePreserving Z P
      (((radialLaw u).prod (radialLaw u)).withDensity (fun z => ENNReal.ofReal (k z))))
    (G : Ω → ℂ) (hG : MemLp G (ENNReal.ofReal (6 : ℝ)) P) :
    let E := fun z : ℝ × ℝ => (v z.1/(u z.1 : ℂ))*conj (w z.2/(u z.2 : ℂ))
    let K := ∫ z, k z^(5/2 : ℝ) ∂(radialLaw u).prod (radialLaw u)
    MemLp (E ∘ Z) (ENNReal.ofReal (6/5 : ℝ)) P ∧
    Integrable (fun ω => E (Z ω)*G ω) P ∧
    (∫ ω, ‖E (Z ω)*G ω‖ ∂P) ≤
      K^(1/3 : ℝ) * sqrt (∫ r in Ioc 0 1, ‖v r‖^2) * sqrt (∫ r in Ioc 0 1, ‖w r‖^2) *
        (∫ ω, ‖G ω‖^(6 : ℝ) ∂P)^(1/6 : ℝ) := by
  intro E K
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let πu := radialLaw u
  let η := (πu.prod πu).withDensity (fun z => ENNReal.ofReal (k z))
  letI : SFinite πu := inferInstanceAs (SFinite (μ.withDensity (fun x => ENNReal.ofReal (u x^2))))
  have hm : AEMeasurable u μ :=
    ((hu.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).aemeasurable
  have hpos : ∀ᵐ x ∂μ, 0 < u x := by
    change ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), 0 < u x
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact (ae_restrict_mem measurableSet_Ioo).mono hp
  have H₁ := ground_endpoint_norm μ hm hpos v hv
  have H₂ := ground_endpoint_norm μ hm hpos w hw
  have H := endpoint_pair_moment πu _ _ H₁.1 H₂.1 hk hkpos hkq
  have eInt : MemLp E (ENNReal.ofReal (6/5 : ℝ)) η := H.1
  have h := eInt.comp_measurePreserving hZ
  have hconj : Real.HolderConjugate (6/5) 6 :=
    (Real.holderConjugate_iff_eq_conjExponent (by norm_num)).mpr (by norm_num)
  haveI := hconj.ennrealOfReal
  refine ⟨h, h.integrable_mul hG, ?_⟩
  have holder := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (ae_of_all P (fun ω => norm_nonneg (E (Z ω)))) (ae_of_all P (fun ω => norm_nonneg (G ω)))
    h.norm hG.norm
  have changeLaw : (∫ ω, ‖E (Z ω)‖^(6/5 : ℝ) ∂P) = ∫ z, ‖E z‖^(6/5 : ℝ) ∂η := by
    have hmap : P.map Z = η := hZ.map_eq
    rw [← hmap] at eInt ⊢
    exact (integral_map hZ.measurable.aemeasurable
      ((eInt.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable)).symm
  rw [changeLaw] at holder
  simp only [norm_mul]
  apply holder.trans
  norm_num only [show (1/(6/5) : ℝ)=5/6 by norm_num]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _)
  have eh : (∫ z, ‖E z‖^(6/5 : ℝ) ∂η) ≤
      K^(2/5 : ℝ)*((∫ r, ‖v r‖^2 ∂μ)*(∫ r, ‖w r‖^2 ∂μ))^(3/5 : ℝ) := by
    simpa only [←H₁.2,←H₂.2] using H.2
  apply (Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) eh
    (by norm_num : 0 ≤ (5/6 : ℝ))).trans_eq
  have kn : 0 ≤ K := integral_nonneg fun z => Real.rpow_nonneg (hkpos z) _
  have vn : 0 ≤ ∫ r, ‖v r‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have wn : 0 ≤ ∫ r, ‖w r‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [Real.mul_rpow (Real.rpow_nonneg kn _) (Real.rpow_nonneg (mul_nonneg vn wn) _),
    ←Real.rpow_mul kn,←Real.rpow_mul (mul_nonneg vn wn)]
  norm_num only [show (2/5*(5/6) : ℝ)=1/3 by norm_num, show (3/5*(5/6) : ℝ)=1/2 by norm_num,
    ←Real.sqrt_eq_rpow, Real.sqrt_mul vn,mul_assoc,μ]

end UV.MovingChargedDepth
