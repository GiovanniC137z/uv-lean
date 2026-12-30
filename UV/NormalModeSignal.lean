import UV.NormalModeFeature

/-! Full transverse matrix with the observed normalization, including the unaveraged Maxwell pole. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.NormalCovariance
open UV.SectorPlane UV.NormalPrecision UV.RootMagneticPhysicalFourier UV.RevisionSpectrum
variable {d : ℕ} {z L : ℝ}


open Submodule
def projected (p u : OSFourSpace) := (ℝ ∙ p)ᗮ.starProjection u
def amplitude (hz : 0<z) (p : OSFourSpace) (r : Normal d) (u : OSFourSpace) : Signals d :=
  WithLp.toLp 2 fun i => projected p u i • sample hz r
def weight (z : ℝ) (d : ℕ) := (2*z)^(((d:ℝ)-1)/2)
def observed (hz : 0<z) (p : OSFourSpace) (r : Normal d) (u : OSFourSpace) :=
  weight z d • amplitude hz p r u

theorem rescale (hz : 0<z) (d : ℕ) : weight z d ^ 2=(2*z)^d/(2*z) := by
  have h : 0<2*z := by positivity
  rw [weight,←Real.rpow_mul_natCast h.le]
  push_cast
  rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ)≠0),Real.rpow_sub h,Real.rpow_one,Real.rpow_natCast]

theorem gram (hz : 0<z) (p u v : OSFourSpace) (r s : Normal d) :
    ⟪amplitude hz p r u,amplitude hz p s v⟫=⟪u,projected p v⟫*(shape z (r-s)/(2*z)^d) := by
  have he : ⟪projected p u,projected p v⟫=⟪u,projected p v⟫ := by
    unfold projected
    rw [Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)]
  rw [←he,PiLp.inner_apply,PiLp.inner_apply (projected p u),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪projected p u i • sample hz r, projected p v i • sample hz s⟫=_
  rw [real_inner_smul_left,real_inner_smul_right,sampled hz,RCLike.inner_apply,conj_trivial]
  ring

theorem observed_gram (hz : 0<z) (p u v : OSFourSpace) (r s : Normal d) :
    ⟪observed hz p r u,observed hz p s v⟫ =
      ⟪u,projected p v⟫/(2*z) * shape z (r-s) := by
  rw [observed,observed,real_inner_smul_left,real_inner_smul_right,gram,←mul_assoc,
    ←sq,rescale hz]
  field_simp

theorem colocated (hz : 0<z) (p u v : OSFourSpace) (r : Normal d) :
    ⟪observed hz p r u,observed hz p r v⟫=⟪u,projected p v⟫/(2*z) := by
  simp [observed_gram,shape]

end UV.NormalCovariance
