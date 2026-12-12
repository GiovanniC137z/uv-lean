import UV.WilsonSmoothCurvature

/-! Exact equality between the compact Haar presentation of the common
history law and the product of the prescribed densities in real lengths. -/
noncomputable section
namespace UV.WilsonCharge.Chart
open MeasureTheory Set UV.WilsonWiener UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
open scoped ENNReal
attribute [local instance] Real.fact_zero_lt_one

private abbrev Cube := Set.univ.pi fun _ : Fin 4 => Ioc (0:ℝ) (0+1)
private abbrev R := 2*Real.pi

private theorem chart_preimage :
    MeasurePreserving chartPoint ((volume : Measure (Fin 4→ℝ)).restrict Cube)
      (Measure.pi fun _ : Fin 4 => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
  have one : MeasurePreserving ((↑) : ℝ→UnitAddCircle)
      (volume.restrict (Ioc (0:ℝ) (0+1))) AddCircle.haarAddCircle := by
    simpa only [AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul] using
      UnitAddCircle.measurePreserving_mk 0
  have all := measurePreserving_pi (fun _ : Fin 4 => volume.restrict (Ioc (0:ℝ) (0+1)))
    (fun _ => (AddCircle.haarAddCircle : Measure UnitAddCircle))
    (f:=fun _ => ((↑) : ℝ→UnitAddCircle)) (fun _ => one)
  rw [← Measure.restrict_pi_pi] at all
  exact all

private theorem read_cube (x : Fin 4→ℝ) (hx : x∈Cube) :
    cellLength (chartPoint x)=R • x := by
  funext j
  let t : Ioc (0:ℝ) (0+1) := ⟨x j,hx j (Set.mem_univ _)⟩
  exact congrArg (fun z => R*(z:ℝ))
    (congrArg Subtype.val ((AddCircle.equivIoc (1:ℝ) 0).apply_symm_apply t))

namespace Density
variable (u : Density)
def productDensity (h : Fin 4 → ℝ) := ∏ j,u.f (h j)

private theorem zero_off (x : Fin 4→ℝ) (hx : x∉Cube) : u.productDensity (R • x)=0 := by
  by_contra hn
  apply hx
  intro j _
  have h : u.f ((R • x) j) ≠ 0 := fun z => hn (Finset.prod_eq_zero (Finset.mem_univ j) z)
  have b : R*x j ∈ Icc (1:ℝ) 2 := u.support h
  have r : 2<R := by unfold R; linarith [Real.pi_gt_three]
  constructor
  · by_contra! hh; linarith [b.1,mul_nonpos_of_nonneg_of_nonpos (show 0≤R by linarith) hh]
  · by_contra! hh; linarith [b.2,mul_le_mul_of_nonneg_left hh.le (show 0≤R by linarith)]

theorem cell_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (F : (Fin 4→ℝ) → E) (mF : Measurable F) :
    (∫ x,u.density x • F (cellLength x) ∂(Measure.pi fun _ : Fin 4 =>
      (AddCircle.haarAddCircle : Measure UnitAddCircle))) =
    (R^4)⁻¹ • ∫ h,u.productDensity h • F h := by
  have mc : Measurable cellLength := measurable_pi_lambda _ fun j =>
    measurable_const.mul ((measurable_pi_apply j).comp chart_rep_measurable)
  have hm : Measurable (fun x => u.density x • F (cellLength x)) := u.continuous.measurable.smul (mF.comp mc)
  let G := fun h => u.productDensity h • F h
  rw [← chart_preimage.map_eq,integral_map chart_preimage.measurable.aemeasurable hm.aestronglyMeasurable]
  calc
    _ = ∫ x in Cube,G (R • x) := by
      apply setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
      intro x hx
      simp only [density,G,productDensity,read_cube x hx]
    _ = ∫ x,G (R • x) := setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp only [G,u.zero_off x hx,zero_smul])
    _ = _ := by
      simpa only [Module.finrank_pi,Fintype.card_fin] using
        Measure.integral_comp_smul_of_nonneg volume G R (hR:=by unfold R; positivity)

theorem mass_real (norm : ∫ h,u.f h=1) : u.mass=(R^4)⁻¹ := by
  have eq := u.cell_integral (fun _ => (1:ℝ)) measurable_const
  simpa only [mass,smul_eq_mul,mul_one,productDensity,
    integral_fintype_prod_volume_eq_pow,norm,Fintype.card_fin,one_pow] using eq

theorem iid {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (norm : ∫ h,u.f h=1) (F : (Fin 4→ℝ) → E) (mF : Measurable F) :
    (∫ t,F (fun j => (t j:ℝ)) ∂u.law)=∫ h,u.productDensity h • F h := by
  have meas : Measurable (fun t : Bare.Lengths => F (fun j => (t j:ℝ))) :=
    mF.comp (measurable_pi_lambda _ fun j => measurable_subtype_coe.comp (measurable_pi_apply j))
  rw [u.average _ meas]
  have eq (x) : u.density x • F (fun j => (readLength x j:ℝ))=u.density x • F (cellLength x) := by
    by_cases hx : u.density x=0
    · rw [hx,zero_smul,zero_smul]
    rw [u.read_eq x hx]
  simp_rw [eq]
  erw [u.cell_integral F mF,← u.mass_real norm,inv_smul_smul₀ u.mass_pos.ne']

end Density
end UV.WilsonCharge.Chart
