import UV.ChordFinishDecay
/-! Nuclearity and the ordinary determinant bound for nonconstant smooth
periodic transverse fields in the original four-spin Fourier basis. -/
noncomputable section
namespace UV.RelativeSoft
open MeasureTheory Set Filter Real UV.HeatLinkMarks UV.FurtherCurvatureShell UV.WilsonCharge
open UV.ThermalPair.Duhamel UV.SectorPlane.WilsonKernel
open scoped ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator ContDiff Topology
local notation "V" => OSFourSpace
variable {d m σ : ℝ} {A : V → V}

namespace Chord
theorem summable_column (hd : 0<d) (hs : σ∈Ioc (0:ℝ) 1)
    (ha : ContDiff ℝ ∞ A) (hp : LatticePeriodic (boxBasis hd) A) (e : ℝ) (i j : Fin 4) :
    let b := boxBasis hd
    let K := relativeSquareKernel b hs e ha.continuous i j
    Summable (fun k => ‖operator (cellVolume b) K (cellMode b (boxMomentum d k))‖) := by
  intro b K
  obtain ⟨B,_,lo⟩ := decay hs.1 ha hp 0 i j
  obtain ⟨C,_,hi⟩ := decay hs.1 ha hp e i j
  apply ((packet_sum hd).mul_left (C+B)).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro k
  let q := boxMomentum d k
  let v := cellMode b q
  have hv : ‖v‖ = 1 := (relative_chord_box_orthonormal hd).norm_eq_one k
  suffices ‖operator (cellVolume b) K v‖ ≤ ((C+B)*normalPacketWeight q)*‖v‖ by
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

open private norm_sq_tsum from UV.WilsonChargeHSOperator

theorem inject_spin {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v : TorusMode → H} (hv : Orthonormal ℂ v) (i : Fin 4) (y : H) :
    ∃ w : ℓ²(RelativeSpinMode,ℂ), ‖w‖≤‖y‖ ∧
      ∀ p : RelativeSpinMode, w p = if p.1=i then ⟪v p.2,y⟫ else 0 := by
  classical
  let f := fun p : RelativeSpinMode => if p.1=i then ⟪v p.2,y⟫ else 0
  have row (j : Fin 4) : Summable (fun k => ‖f (j,k)‖^2) := by
    by_cases eq : j=i
    · simpa [f,eq] using hv.inner_products_summable y
    · simp [f,eq]; exact summable_zero
  have sm : Summable (fun p => ‖f p‖^2) := (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    ⟨row,summable_of_finite_support (Set.toFinite _)⟩
  let w : ℓ²(RelativeSpinMode,ℂ) := ⟨f,memℓp_gen (by simpa using sm)⟩
  refine ⟨w,?_,fun _ => rfl⟩
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [←norm_sq_tsum]
  change (∑' p, ‖f p‖^2) ≤ _
  rw [sm.tsum_prod,tsum_fintype,Finset.sum_eq_single i]
  · simpa [f] using hv.tsum_inner_products_le y
  · intro j _ eq; simp [f,eq]
  · simp

theorem full_column (hd : 0<d) (hm : 0<m) (hs : σ∈Ioc (0:ℝ) 1)
    (ha : ContDiff ℝ ∞ A) (hp : LatticePeriodic (boxBasis hd) A) (e : ℝ) :
    ∃ w : RelativeSpinMode → ℓ²(RelativeSpinMode,ℂ), Summable (fun k => ‖w k‖) ∧
    ∀ l k, w k l = relativeSpinMatrix hd hs e m ha.continuous l k := by
  classical
  let b := boxBasis hd
  let v := fun k => cellMode b (boxMomentum d k)
  have hv : Orthonormal ℂ v := relative_chord_box_orthonormal hd
  let y := fun i j k => operator (cellVolume b) (relativeSquareKernel b hs e ha.continuous i j) (v k)
  choose u hu eq using fun i j k => inject_spin hv i (y i j k)
  let P := fun k => freeDiracPropagator m (boxMomentum d k)
  have bound k : ‖P k‖ ≤ m⁻¹ := by
    unfold P
    rw [wilson_free_propagator_norm hm]
    apply inv_anti₀ hm
    exact (Real.le_sqrt hm.le (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
  let w := fun k : RelativeSpinMode => ∑ i : Fin 4, ∑ j : Fin 4, P k.2 j k.1 • u i j k.2
  refine ⟨w,?_,?_⟩
  · apply (summable_prod_of_nonneg (fun k => norm_nonneg (w k))).mpr
    refine ⟨fun a => ?_,summable_of_finite_support (Set.toFinite _)⟩
    have sm : Summable (fun k => ∑ i : Fin 4, ∑ j : Fin 4, m⁻¹*‖y i j k‖) :=
      summable_sum fun i _ => summable_sum fun j _ => (summable_column hd hs ha hp e i j).mul_left _
    apply sm.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro k
    apply (norm_sum_le ..).trans
    apply Finset.sum_le_sum; intro i _
    apply (norm_sum_le ..).trans
    apply Finset.sum_le_sum; intro j _
    rw [norm_smul]
    exact mul_le_mul ((wilson_matrix_entry_le_opnorm ..).trans (bound k)) (hu i j k)
      (norm_nonneg _) (by positivity)
  · rintro ⟨r,l⟩ ⟨a,k⟩
    simp only [w,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,eq]
    rw [Finset.sum_eq_single r]
    · simp only [if_true,relativeSpinMatrix,Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm ..
    · intro i _ h; simp [Ne.symm h]
    · simp

end Chord

/-- On the full spin-momentum Hilbert space, the rank-one expansion by
incoming columns has finite total trace cost, for each harmonic background. -/
theorem relative_chord_smooth_nuclear (hd : 0<d) (hm : 0<m) (hs : σ∈Ioc (0:ℝ) 1)
    (ha : ContDiff ℝ ∞ A) (hp : LatticePeriodic (boxBasis hd) A) (e : ℝ) :
    let b := modeBasis RelativeSpinMode
    ∃ T : Op (ℓ²(RelativeSpinMode,ℂ)), ∃ C : ℝ, NuclearCost RelativeSpinMode T C ∧
      ∀ l k,⟪b l,T (b k)⟫ = relativeSpinMatrix hd hs e m ha.continuous l k := by
  classical
  intro b
  obtain ⟨v,sm,eq⟩ := Chord.full_column hd hm hs ha hp e
  have mass : Summable (fun k => ‖b k‖*‖v k‖) := by simpa only [b.orthonormal.norm_eq_one,one_mul] using sm
  let R := fun k => (innerSL ℂ (b k)).smulRight (v k)
  have ops : Summable R := mass.of_norm_bounded fun k => by simp [R,ContinuousLinearMap.norm_smulRight_apply]
  refine ⟨∑' k,R k,∑' k,‖b k‖*‖v k‖,⟨b,v,mass,le_rfl,ops.hasSum⟩,?_⟩
  have action k : (∑' j,R j) (b k)=v k := by
    have H := (ContinuousLinearMap.apply ℂ (ℓ²(RelativeSpinMode,ℂ)) (b k)).hasSum ops.hasSum
    apply H.unique
    convert hasSum_ite_eq k (v k) using 1
    funext j
    change ⟪b j,b k⟫ • v j=_
    rw [orthonormal_iff_ite.mp b.orthonormal]
    by_cases hj : j=k <;> simp [hj]
  intro l k
  rw [action,←b.repr_apply_apply]
  exact eq l k

theorem relative_chord_smooth_diagonal (hd : 0<d) (hm : 0<m) (hs : σ∈Ioc (0:ℝ) 1)
    (ha : ContDiff ℝ ∞ A) (hp : LatticePeriodic (boxBasis hd) A) (e : ℝ) :
    Summable (fun k => ∑ i : Fin 4, relativeSpinMatrix hd hs e m ha.continuous (i,k) (i,k)) := by
  obtain ⟨v,sm,eq⟩ := Chord.full_column hd hm hs ha hp e
  apply summable_sum; intro i _
  apply (sm.comp_injective (show Function.Injective (fun k : TorusMode => (i,k)) from fun _ _ h => (Prod.mk.inj h).2)).of_norm_bounded
  intro k
  rw [←eq]
  exact lp.norm_apply_le_norm (by norm_num) (v (i,k)) (i,k)

/-- The ordinary determinant limit and its field-independent bound no longer
require a trace or convergence hypothesis on the spin diagonal. -/
theorem relative_chord_smooth_bound (hd : 0<d) (hm : 0<m) :
    ∃ C : ℝ, 0≤C ∧ ∀ σ (hs : σ∈Ioc (0:ℝ) 1), ∀ e {A : V → V}
      (ha : ContDiff ℝ ∞ A), LatticePeriodic (boxBasis hd) A →
      ∃ z : ℂ, Tendsto (fun s : Finset TorusMode =>
        (1+spinCut (relativeSpinMatrix hd hs e m ha.continuous) s).det) atTop (𝓝 z) ∧
        ‖z‖ ≤ exp (C/σ^4) := by
  obtain ⟨C,hC,H⟩ := relative_chord_ordinary_limit hd hm
  exact ⟨C,hC,fun _ hs e _ ha hp => H _ hs e ha.continuous (relative_chord_smooth_diagonal hd hm hs ha hp e)⟩

end UV.RelativeSoft
