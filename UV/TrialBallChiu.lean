import UV.TrialWard

/-! Identification with the full Ball–Chiu choice. Real divided
differences extend across all pairs of equal invariants for the
massive profile. -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Matrix.Norms.Operator RealInnerProductSpace
namespace UV.SectorPlane.Trial

def clifford : DiracMomentum →ₗ[ℝ] DiracMatrix where
  toFun := diracSlash
  map_add' := diracSlash_add
  map_smul' h v := by
    rw [diracSlash_real_smul]
    ext i j
    simp [Complex.real_smul]

theorem reverse_slope (f : ℂ → ℂ) (u v : ℂ) : dslope f u v = dslope f v u := by
  by_cases h : u = v
  · rw [h]
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  rw [difference,←neg_sub v u,neg_mul,difference,neg_sub]

theorem ball_chiu (a m : ℝ) {M : ℝ} (hm : 0 < M) (k l : DiracMomentum) (ν : Fin 4) :
    symbolVertex (profile a M) m k l ν =
      ballChiuContract clifford (fun t => ((kernel a M t)⁻¹:ℝ))
        (fun t => (m:ℂ)*((kernel a M t)⁻¹:ℝ)) k l (EuclideanSpace.single ν 1) := by
  have hA := ((inverseKernel_invariant_hasDerivAt a M
    (show ‖l‖^2 + M^2 ≠ 0 by positivity)).ofReal_comp).differentiableAt
  unfold symbolVertex ballChiuContract
  dsimp only
  rw [reverse_slope,profile_slope a hm (by positivity) (by positivity),
    profile_real a M (u := ‖k‖^2) (by positivity),profile_real a M (u := ‖l‖^2) (by positivity),
    dslope_complex_const_mul _ _ _ _ hA]
  simp only [clifford,LinearMap.coe_mk,AddHom.coe_mk,diracSlash_single,freeDiracSymbol,
    EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,one_mul,PiLp.add_apply,
    Complex.ofReal_add,Complex.ofReal_inv]
  module

theorem joint_slope (a : ℝ) {M : ℝ} (hm : 0 < M) (k l : DiracMomentum) :
    dslope (profile a M) ((‖k‖^2:ℝ):ℂ) ((‖l‖^2:ℝ):ℂ) =
      (inverseKernelJointSlope a M (‖k‖^2) (‖l‖^2):ℂ) := by
  rw [profile_slope a hm (by positivity) (by positivity),
    ←inverseKernel_dslope_formula a M (by positivity) (by positivity),
    ←inverseKernel_complex_dslope a M _ _ (by positivity)]
  simp only [Complex.ofReal_inv]

theorem continuous_vertex (a m : ℝ) {M : ℝ} (hm : 0 < M) (ν : Fin 4) :
    Continuous (fun p : DiracMomentum × DiracMomentum =>
      symbolVertex (profile a M) m p.1 p.2 ν) := by
  have hc : Continuous (fun k : DiracMomentum => profile a M (‖k‖^2:ℝ)) := by
    have he : (fun k : DiracMomentum => profile a M (‖k‖^2:ℝ)) =
        (fun k : DiracMomentum => (((kernel a M (‖k‖^2))⁻¹:ℝ):ℂ)) := by
      funext k
      rw [profile_real a M (by positivity),Complex.ofReal_inv]
    rw [he]
    exact Complex.continuous_ofReal.comp ((inverseKernel_continuous a M).comp (by fun_prop))
  have hd : Continuous (freeDiracSymbol m) := by
    unfold freeDiracSymbol
    exact (clifford.continuous_of_finiteDimensional.const_smul _).add continuous_const
  have hi := inverseKernel_continuous a M
  have hj := exp_dslope_continuous
  simp only [symbolVertex,joint_slope a hm,inverseKernelJointSlope]
  refine Continuous.add (((hc.comp continuous_fst).add (hc.comp continuous_snd)).div_const 2
    |>.smul continuous_const) (Continuous.smul ?_ ((hd.comp continuous_fst).add (hd.comp continuous_snd)))
  refine Continuous.div_const (Continuous.mul (by fun_prop) (Complex.continuous_ofReal.comp ?_)) _
  refine Continuous.div (Continuous.mul (Continuous.mul (hi.comp (by fun_prop)) continuous_const)
    (hj.comp (by fun_prop))) (by fun_prop) ?_
  intro p
  positivity

theorem bubble_obstruction {a M m e : ℝ} (ha : 0 < a) (hM : 0 < M) (hm : 0 < m) (he : e ≠ 0) :
    let G := symbolVertex (profile a M) m
    Tendsto (fun k => (dressedWardBubbleTrace G a M m e k).re)
      (cocompact DiracMomentum) (𝓝 (-4 * e ^ 2 * a ^ 2)) ∧
    ∃ μ, ¬ Integrable (dressedWardBubbleComponent G a M m e μ μ) :=
  ⟨dressedWardBubbleTrace_tendsto _ a M e hm (ward a M m)
    (fun _ _ μ => (continuous_vertex a m hM μ).continuousAt),
   dressedWardBubble_exists_nonintegrable_component _ ha he hm M (ward a M m)
    (fun _ _ μ => (continuous_vertex a m hM μ).continuousAt)⟩

end UV.SectorPlane.Trial
