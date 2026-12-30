import UV.AxialCommon

/-! Tensoring complete radial bases with the Fourier modes. Multiplicity and the neutral mode are preserved. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialGreen

open UV.CollarEigenmode UV.ExpandedNeutralRadial UV.RoughCurvature UV.QuarticTrace
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
local notation "μ" => radialMeasure
local notation "J" => Ioc (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩
variable {r s d b z w t v : ℝ}

open UV.ExpandedRadialOperator UV.ThermalPair.Duhamel


section
variable {ι : ℤ → Type} (B : ∀ j, HilbertBasis (ι j) ℂ ComplexRadialL2)

def unitMode (p : Σ j,ι j) : Circle := lp.single 2 p.1 (B p.1 p.2)

theorem unitMode_orthonormal : Orthonormal ℂ (unitMode B) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨j,i⟩ ⟨k,m⟩
  by_cases e : j=k
  · subst k
    simp only [unitMode,lp.inner_single_left,lp.single_apply_self,orthonormal_iff_ite.mp
      (B j).orthonormal,Sigma.mk.injEq,heq_eq_eq,true_and]
  simp only [unitMode,lp.inner_single_left,lp.single_apply_ne _ _ _ e,inner_zero_right,
    Sigma.mk.injEq,e,false_and,if_false]

theorem unitMode_full :
    (Submodule.span ℂ (Set.range (unitMode B)))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  change x=0
  apply lp.ext
  funext j
  have h (i) : ⟪B j i,x j⟫_ℂ=0 := by
    have e : ⟪unitMode B ⟨j,i⟩,x⟫_ℂ=0 := hx _ (Submodule.subset_span ⟨⟨j,i⟩,rfl⟩)
    simpa only [unitMode,lp.inner_single_left] using e
  have hs : HasSum (fun _ : ι j => (0:ComplexRadialL2)) (x j) := by
    simpa only [(B j).repr_apply_apply,h,zero_smul] using (B j).hasSum_repr (x j)
  exact hs.unique hasSum_zero

def circleBasis : HilbertBasis (Σ j,ι j) ℂ Circle :=
  HilbertBasis.mkOfOrthogonalEqBot (unitMode_orthonormal B) (unitMode_full B)

theorem circleBasis_apply (p) : circleBasis B p=unitMode B p :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) _

end

def relativeInverse (a : ℝ) := inverse 0-inverse a

theorem relative_mode (a : ℝ) (j : ℤ) (f : RealRadialL2) :
    relativeInverse a (lp.single 2 j (complexEmbed f)) =
      lp.single 2 j (complexEmbed (delta j (j-a) f)) := by
  apply lp.ext
  funext k
  rw [relativeInverse,ContinuousLinearMap.sub_apply,lp.coeFn_sub,Pi.sub_apply,
    inverse_apply,inverse_apply,sub_zero]
  by_cases e : k=j
  · subst k
    simp only [lp.single_apply_self,G_embed,delta,ContinuousLinearMap.sub_apply,map_sub]
  simp only [lp.single_apply_ne _ _ _ e,map_zero,sub_zero]

end UV.AxialGreen
