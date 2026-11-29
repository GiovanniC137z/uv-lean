import UV.HeatLinkChiralKernel
import UV.ContinueWilsonKernelOperator

/-! Spin counting and endpoint exchange on the period cell give the
factor of one half in the squared norm of a single chiral block. -/

noncomputable section
open MeasureTheory Real Set UV.SectorPlane
open scoped ENNReal ComplexConjugate ComplexInnerProductSpace
namespace UV.HeatLinkMarks

def blockCost (u : Bool) (v : SpinHS) : ℝ≥0∞ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ‖v (spinSlot u i,spinSlot (!u) j)‖ₑ^2

theorem block_split (v : SpinHS) (h : ∀ (u : Bool) (i j : Fin 2), v (spinSlot u i,spinSlot u j)=0) :
    blockCost true v+blockCost false v=‖v‖ₑ^2 := by
  let f := fun i j : Fin 4 => ‖v (i,j)‖ₑ^2
  have hz (u : Bool) (i j : Fin 2) : f (spinSlot u i) (spinSlot u j)=0 := by simp [f,h]
  have sum4 (g : Fin 4 → ℝ≥0∞) : (∑ i, g i)=(∑ i, g (spinSlot true i))+(∑ i, g (spinSlot false i)) := by
    simp [Fin.sum_univ_four,Fin.sum_univ_two,spinSlot,add_comm,add_assoc,add_left_comm]
  have he : ‖v‖ₑ^2=∑ i, ∑ j, f i j := by
    rw [←ofReal_norm_eq_enorm,←ENNReal.ofReal_pow (norm_nonneg _),EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    apply Finset.sum_congr rfl; intro i _
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    simp only [f, ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]
  rw [he,sum4 (fun i => ∑ j, f i j)]
  simp_rw [sum4 (f _)]
  simp only [hz,Finset.sum_const_zero,zero_add,add_zero,blockCost]
  rfl

private theorem spin_integral (b : NormalReciprocalBasis) {f : ChiralPoint → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂chiralVolume b)=∫⁻ x, ∑ i : Fin 2, f (x,i) ∂cellVolume b := by
  rw [chiralVolume,lintegral_prod f hf.aemeasurable]
  simp only [lintegral_count,tsum_fintype]

private theorem pair_integral (b : NormalReciprocalBasis) {f : ChiralPoint × ChiralPoint → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂(chiralVolume b).prod (chiralVolume b)) =
      ∫⁻ x, ∫⁻ y, ∑ i : Fin 2, ∑ j : Fin 2, f ((x,i),(y,j)) ∂cellVolume b ∂cellVolume b := by
  rw [lintegral_prod f hf.aemeasurable,spin_integral b hf.lintegral_prod_right']
  apply lintegral_congr; intro x
  have he (p : ChiralPoint) := spin_integral b (f := fun q => f (p,q)) (hf.comp (measurable_const.prodMk measurable_id))
  simp_rw [he]
  symm
  exact lintegral_finset_sum _ (fun i _ => Finset.measurable_sum _ fun j _ =>
    hf.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))

theorem section_cost {b : NormalReciprocalBasis} {σ : ℝ} (hσ : 0<σ) (e m : ℝ)
    {A : OSFourSpace → OSFourSpace} (hA : Continuous A) (u : Bool) :
    let K := chiralKernel u b hσ e m hA
    (∫⁻ p : ChiralPoint × ChiralPoint, ‖K.val p.1 p.2‖ₑ^2 ∂(chiralVolume b).prod (chiralVolume b)) =
      ‖(m:ℂ)⁻¹‖ₑ^2 * ∫⁻ x, ∫⁻ y, blockCost u (endpointSpin b σ e A x y) ∂cellVolume b ∂cellVolume b := by
  intro K
  rw [pair_integral b (K.measurable.enorm.pow_const 2)]
  let c := ‖(m:ℂ)⁻¹‖ₑ^2
  have h (x y : OSFourSpace) : (∑ i : Fin 2, ∑ j : Fin 2, ‖K.val (x,i) (y,j)‖ₑ^2) =
      c*blockCost u (endpointSpin b σ e A x y) := by
    simp [K,chiralKernel,blockCost,c,enorm_mul,mul_pow,mul_add]
  simp_rw [h,lintegral_const_mul' c _ (by dsimp [c]; finiteness)]
  rfl

theorem block_cost_measurable {b : NormalReciprocalBasis} {σ : ℝ} (hσ : 0<σ) (e : ℝ)
    {A : OSFourSpace → OSFourSpace} (hA : Continuous A) (u : Bool) :
    Measurable (fun p : OSFourSpace × OSFourSpace => blockCost u (endpointSpin b σ e A p.1 p.2)) :=
  Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (endpoint_entry_measurable b hσ e hA (spinSlot u i) (spinSlot (!u) j)).enorm.pow_const 2

theorem integrated_half {b : NormalReciprocalBasis} {σ : ℝ} (hσ : 0<σ) (e : ℝ)
    {A : OSFourSpace → OSFourSpace} (hA : Continuous A) (hper : LatticePeriodic b A) :
    let f := fun u x y => blockCost u (endpointSpin b σ e A x y)
    (2:ℝ≥0∞)*(∫⁻ x, ∫⁻ y, f false x y ∂cellVolume b ∂cellVolume b) =
      ∫⁻ x, ∫⁻ y, ‖endpointSpin b σ e A x y‖ₑ^2 ∂cellVolume b ∂cellVolume b := by
  intro f
  have h (x y : OSFourSpace) : f false y x=f true x y := by
    unfold f blockCost
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    have hn := congrArg norm (endpoint_skew hper hσ e x y (spinSlot true i) (spinSlot false j))
    simp only [RCLike.norm_conj,norm_neg] at hn
    simp only [←ofReal_norm_eq_enorm]
    exact congrArg (fun t => ENNReal.ofReal t ^ 2) hn
  have hm (u) : Measurable (Function.uncurry (f u)) := block_cost_measurable (b := b) hσ e hA u
  have hs : (∫⁻ x, ∫⁻ y, f false x y ∂cellVolume b ∂cellVolume b) =
      ∫⁻ x, ∫⁻ y, f true x y ∂cellVolume b ∂cellVolume b := by
    rw [lintegral_lintegral_swap (f := f false) (hm false).aemeasurable]
    simp_rw [h]
  rw [two_mul]
  calc
    _ = (∫⁻ x, ∫⁻ y, f true x y ∂cellVolume b ∂cellVolume b) +
      ∫⁻ x, ∫⁻ y, f false x y ∂cellVolume b ∂cellVolume b := congrArg (· + _) hs
    _ = _ := by
      rw [←lintegral_add_left (Measurable.lintegral_prod_right (f := f true) (hm true))]
      apply lintegral_congr; intro x
      have hx : Measurable (f true x) := Measurable.of_uncurry_left (f := f true) (hm true)
      rw [←lintegral_add_left hx (f false x)]
      apply lintegral_congr; intro y
      exact block_split _ (endpoint_same b hσ e A x y)

end UV.HeatLinkMarks
