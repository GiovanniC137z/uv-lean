import UV.ChordFinishNuclear
/-! Arbitrary-order decay on incoming Fourier spin components at a fixed smooth background. -/
noncomputable section
namespace UV.RelativeSoft.Chord
open Set Real MeasureTheory Filter UV.HeatLinkMarks UV.FurtherCurvatureShell UV.SectorPlane
open scoped ContDiff Topology RealInnerProductSpace Matrix.Norms.L2Operator
local notation "V" => OSFourSpace
theorem rapid (N : ℕ) {σ : ℝ} (hσ : 0<σ) {b : NormalReciprocalBasis} {A : V → V}
    (ha : ContDiff ℝ ∞ A) (hp : LatticePeriodic b A) (e : ℝ) (i j : Fin 4) :
    ∃ C : ℝ, 0≤C ∧ ∀ x q, ‖∫ z,phase q z*liftedEntry σ e A x z i j‖ ≤ C*((1+‖q‖)^N)⁻¹ := by
  let U := V × {w : V // ‖w‖ ≤ 1}
  let v := fun p : U => p.2.val
  have cv : Continuous v := continuous_subtype_val.comp continuous_snd
  have hv (p : U) : ‖v p‖ ≤ 1 := p.2.property
  have a := phaseJet N ha hp e (x:=fun p : U => p.1) continuous_fst cv hv
  have j0 := a.mul ((fixed v N (((2*σ^2)⁻¹:ℝ):ℂ)).mul ((disp N cv hv).map (slashMap i j)))
  let f := fun (p : U) z => chordPhase e A p.1 z * ((((2*σ^2)⁻¹:ℝ):ℂ)*diracSlash z i j)
  have jf : Jet v f N := j0
  have eq p z : amp σ f p z = liftedEntry σ e A p.1 z i j := by
    simp only [amp,f,liftedEntry,spinKernel,Matrix.smul_apply,Complex.real_smul,div_eq_mul_inv,Complex.ofReal_mul]
    ring
  obtain ⟨B,hB,L⟩ := transform_bound hσ jf.poly
  obtain ⟨C,hC,H⟩ := powers hσ jf cv hv
  refine ⟨2^N*(B+C),by positivity,fun x q => ?_⟩
  let h := ‖q‖⁻¹ • q
  have hh : ‖h‖ ≤ 1 := by
    simp only [h,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_le_one
  let p : U := (x,⟨h,hh⟩)
  have e' : |⟪v p,q⟫| = ‖q‖ := by
    change |⟪‖q‖⁻¹ • q,q⟫|=_
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    by_cases hz : ‖q‖=0
    · simp [hz]
    · rw [pow_two,←mul_assoc,inv_mul_cancel₀ hz,one_mul,abs_of_nonneg (norm_nonneg _)]
  have high := H p q
  rw [e'] at high
  have low := L p q
  have id : (∫ z,phase q z*liftedEntry σ e A x z i j) = transform σ f p q := by
    simp_rw [transform,eq]; rfl
  rw [id,←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  by_cases hq : ‖q‖ ≤ 1
  · exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : 1+‖q‖ ≤ 2) N)
      (low.trans (le_add_of_nonneg_right hC)) (norm_nonneg _) (by positivity)
  · apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by linarith : 1+‖q‖ ≤ 2*‖q‖) N) (norm_nonneg _)).trans
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (high.trans (le_add_of_nonneg_left hB)) (by positivity)

end UV.RelativeSoft.Chord

namespace UV.RelativeSoft
open MeasureTheory Set Filter Real UV.HeatLinkMarks UV.FurtherCurvatureShell UV.WilsonCharge
open UV.ThermalPair.Duhamel UV.SectorPlane.WilsonKernel
open scoped ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator ContDiff Topology
local notation "V" => OSFourSpace
variable {d m σ : ℝ} {A : V → V}

namespace Chord
theorem rapid_column (N : ℕ) (hd : 0<d) (hs : σ∈Ioc (0:ℝ) 1)
    (ha : ContDiff ℝ ∞ A) (hp : LatticePeriodic (boxBasis hd) A) (e : ℝ) (i j : Fin 4) :
    let b := boxBasis hd
    let K := relativeSquareKernel b hs e ha.continuous i j
    ∃ D : ℝ, 0≤D ∧ ∀ k, ‖operator (cellVolume b) K (cellMode b (boxMomentum d k))‖ ≤ D * ((1+‖boxMomentum d k‖)^N)⁻¹ := by
  intro b K
  obtain ⟨B,bp,lo⟩ := rapid N hs.1 ha hp 0 i j
  obtain ⟨C,cp,hi⟩ := rapid N hs.1 ha hp e i j
  refine ⟨C+B,by positivity,?_⟩
  intro k
  let q := boxMomentum d k
  let v := cellMode b q
  have hv : ‖v‖ = 1 := (relative_chord_box_orthonormal hd).norm_eq_one k
  suffices ‖operator (cellVolume b) K v‖ ≤ ((C+B)*((1+‖q‖)^N)⁻¹)*‖v‖ by
    rwa [hv,mul_one] at this
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [operator_coe (cellVolume b) K v,cellMode_coe b q] with x hx hx'
  rw [hx,show v x=_ from hx']
  have eq : (∫ y,K.val x y*v y ∂cellVolume b)=
      ∫ y,relativeChordEndpoint b σ e A x y (i,j)*normalizedWave b q y ∂cellVolume b := by
    apply integral_congr_ae
    filter_upwards [cellMode_coe b q] with y hy
    exact congrArg (fun z => K.val x y*z) hy
  rw [eq,relative_chord_unfolded_column hd hs.1 e ha.continuous x k i j,norm_mul,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [add_mul]
  exact (norm_sub_le ..).trans (add_le_add (hi x q) (lo x q))

end Chord
end UV.RelativeSoft
