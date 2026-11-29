import UV.ContinueWilsonTorusHS
import UV.ContinueCurvatureModes
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! All Fourier modes (including the charged constant mode) on the
original torus of period 2π with normalized Haar measure. The coordinate
characters separate points, so their orthonormal family is complete. -/

noncomputable section
open MeasureTheory Set Submodule Algebra
open scoped ComplexConjugate ComplexInnerProductSpace
open UV.ExtendCurvaturePotential (Torus normalizedTorusVolume torusCharacter)
open UV.FurtherCurvatureShell (TorusMode)
open UV.ContinueCurvatureModes (torusCharacter_neg torusCharacter_add torus_character_integral)
namespace UV

private instance wilsonPeriod : Fact (0 < (2:ℝ)*Real.pi) := ⟨by positivity⟩

private def wilsonAlgebra : StarSubalgebra ℂ C(Torus,ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range torusCharacter)
  star_mem' := by
    change Algebra.adjoin ℂ (range torusCharacter) ≤ star (Algebra.adjoin ℂ (range torusCharacter))
    apply adjoin_le
    rintro _ ⟨k,rfl⟩
    refine subset_adjoin ⟨-k,?_⟩
    ext1 x
    exact torusCharacter_neg k x

private theorem character_zero : torusCharacter 0 = 1 := by
  ext1 x
  simp [torusCharacter]

private theorem coordinate_character (i : Fin 4) (x : Torus) : torusCharacter (Pi.single i 1) x = fourier 1 (x i) := by
  simp only [torusCharacter,ContinuousMap.prod_apply,ContinuousMap.comp_apply,ContinuousMap.coe_mk]
  rw [Finset.prod_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,fourier_zero]
  · simp

private theorem wilson_span_dense : (span ℂ (range torusCharacter)).topologicalClosure = ⊤ := by
  classical
  have hspan : wilsonAlgebra.toSubalgebra.toSubmodule = span ℂ (range torusCharacter) := by
    apply adjoin_eq_span_of_subset
    refine .trans (fun x => Submonoid.closure_induction (fun _ => id) ⟨0,character_zero⟩ ?_) subset_span
    rintro _ _ _ _ ⟨m,rfl⟩ ⟨n,rfl⟩
    exact ⟨m+n,ContinuousMap.ext fun x => torusCharacter_add m n x⟩
  have hsep : wilsonAlgebra.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
    refine ⟨_,⟨torusCharacter (Pi.single i 1),subset_adjoin ⟨Pi.single i 1,rfl⟩,rfl⟩,?_⟩
    dsimp only
    rw [coordinate_character,coordinate_character,fourier_one,fourier_one,Ne,Subtype.coe_inj]
    exact fun h => hi (AddCircle.injective_toCircle (by positivity : (2:ℝ)*Real.pi≠0) h)
  rw [←hspan]
  exact congrArg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints wilsonAlgebra hsep)

def wilsonFourierMode (k : TorusMode) : WilsonTorusL2 := ContinuousMap.toLp 2 normalizedTorusVolume ℂ (torusCharacter k)

theorem wilson_modes_orthonormal : Orthonormal ℂ wilsonFourierMode := by
  classical
  rw [orthonormal_iff_ite]
  intro k l
  simp only [wilsonFourierMode,ContinuousMap.inner_toLp,←torusCharacter_neg,←torusCharacter_add,torus_character_integral]
  by_cases h : k=l
  · simp [h]
  · simp [h,show l+ -k ≠ 0 from fun e => h (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using e)).symm]

private instance regular_torus : normalizedTorusVolume.Regular := by
  infer_instance

theorem wilson_modes_complete : (span ℂ (range wilsonFourierMode)).topologicalClosure = ⊤ := by
  simpa only [Submodule.map_span,ContinuousLinearMap.coe_coe,
    ←Set.range_comp,Function.comp_def,wilsonFourierMode] using
    (ContinuousMap.toLp_denseRange ℂ normalizedTorusVolume ℂ (p:=(2:ENNReal)) (by norm_num)).topologicalClosure_map_submodule
      wilson_span_dense

def wilsonFourierBasis : HilbertBasis TorusMode ℂ WilsonTorusL2 :=
  HilbertBasis.mk wilson_modes_orthonormal wilson_modes_complete.ge

theorem wilson_basis_mode (k : TorusMode) : wilsonFourierBasis k = wilsonFourierMode k :=
  congrFun (HilbertBasis.coe_mk wilson_modes_orthonormal wilson_modes_complete.ge) k

theorem wilson_basis_coefficient (f : WilsonTorusL2) (k : TorusMode) :
    wilsonFourierBasis.repr f k = ∫ x, conj (torusCharacter k x)*f x ∂normalizedTorusVolume := by
  rw [wilsonFourierBasis.repr_apply_apply,wilson_basis_mode,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(torusCharacter k).coeFn_toLp (p:=2) (𝕜:=ℂ) normalizedTorusVolume] with x hx
  change inner ℂ ((ContinuousMap.toLp 2 normalizedTorusVolume ℂ (torusCharacter k)) x) (f x) = _
  rw [hx,RCLike.inner_apply,mul_comm]

end UV
