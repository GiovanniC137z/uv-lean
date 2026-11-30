import UV.ThermalPairInteractionLadders
import UV.ThermalPairFreeCommutators
import UV.ThermalPairGraphClosure

/-! The two sharp weak oscillator ladders for the full interacting
Hamiltonian graph, including interacting states with infinite occupation
support. All continuations are made through the same free resolvent. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction
open Real
open scoped ComplexInnerProductSpace

private theorem ladder_graph_bounds {d : ℝ} (hd : 0<d) (j : MaxwellMode) :
    ∃ C : ℝ, 0≤C ∧ ∀ ψ : domain d,
      ‖annihilationMap hd j ψ‖ ≤ C*graphSize d ψ.val ∧ ‖creationMap hd j ψ‖ ≤ C*graphSize d ψ.val := by
  let k := photonFrequency d j
  have hk : 0 < sqrt k := sqrt_pos.mpr (photonFrequency_pos hd j)
  let C := (1+sqrt k)/sqrt k
  refine ⟨C,div_nonneg (by positivity) hk.le,?_⟩
  intro ψ
  have b := row_bound hd ψ.val ψ.property j
  have g : 0≤graphSize d ψ.val := sqrt_nonneg _
  constructor
    -- The common bound below uses the larger creation constant.
  · change ‖photonAnnihilationRow hd ψ.val ψ.property j‖ ≤ C*graphSize d ψ.val
    dsimp [C]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hk).2
    nlinarith only [b.1,mul_nonneg hk.le g]
  · change ‖creation hd ψ.val ψ.property j‖ ≤ C*graphSize d ψ.val
    dsimp [C]
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hk).2 (by simpa only [mul_comm ‖creation hd ψ.val ψ.property j‖] using b.2)

private theorem finite_resolvent_input {d m a : ℝ} (ha : 0<a) (x : MatterOccupation)
    (hx : {j | x j ≠ 0}.Finite) : FiniteSupport (physicalFreeResolvent d m ha x) := by
  classical
  refine ⟨hx.toFinset,?_⟩
  intro i hi
  have h0 : x i=0 := by
    by_contra h
    exact hi ((Set.Finite.mem_toFinset _).2 h)
  rw [shiftedDiagonal_apply,h0,mul_zero]

set_option maxHeartbeats 650000 in
/-- Both weak interaction commutators hold on the full free kinetic graph,
even when the state is supported on infinitely many occupations. -/
theorem graph_interaction_ladders {d m a r : ℝ} (hd : 0<d) (ha : 0<a) (ha1 : 1≤a)
    (hr : 0<r) (g : ℝ) (J : MaxwellMode → EndOp) {M : ℝ} (hM : 0≤M)
    (hj : ∀ j,‖J j‖≤M) (fib : ∀ j,Fiber (J j) ∧ Fiber (star (J j))) (i : MaxwellMode) :
    let V := freeResolventToPhotonDomain d m ha
    let W := operator hd hr g J hM hj
    let γ := ((g/sqrt 2*exp (-r*photonFrequency d i)*sqrt (photonFrequency d i):ℝ):ℂ)
    ∀ x y : MatterOccupation,
      ⟪W (V x),annihilationMap hd i (V y)⟫-⟪creationMap hd i (V x),W (V y)⟫ =
        -γ*⟪(V x).val,J i (V y).val⟫ ∧
      ⟪W (V x),creationMap hd i (V y)⟫-⟪annihilationMap hd i (V x),W (V y)⟫ =
        γ*⟪(V x).val,(J i).adjoint (V y).val⟫ := by
  intro V W γ
  let D := physicalFreeResolvent d m ha
  let C := abs (g/sqrt 2)*M*(∑' j,budgetWeight d r j)
  have C0 : 0≤C :=
    mul_nonneg (mul_nonneg (abs_nonneg _) hM) (tsum_nonneg fun _ => mul_nonneg (exp_pos _).le (by positivity))
  obtain ⟨F,_,WF⟩ := bounded_on_free_inverse (m := m) ha ha1 C0 W (operator_bound hd hr g J hM hj)
  obtain ⟨b,b0,bh⟩ := ladder_graph_bounds hd i
  obtain ⟨A,_,hA⟩ := bounded_on_free_inverse (m := m) ha ha1 b0 (annihilationMap hd i) (fun ψ => (bh ψ).1)
  obtain ⟨U,_,hU⟩ := bounded_on_free_inverse (m := m) ha ha1 b0 (creationMap hd i) (fun ψ => (bh ψ).2)
  have ann := extend_weak_commutator D F A U ((-γ) • (J i).comp D) (by
    intro x y _ hy
    rw [WF,WF,hA,hU,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,inner_smul_right]
    have hold := finite_resolvent_input (d := d) (m := m) ha y hy
    exact weak_annihilation hd hr g J hM hj fib (V x) (V y) hold i)
  have cre := extend_weak_commutator D F U A (γ • (J i).adjoint.comp D) (by
    intro x y hx hy
    rw [WF,WF,hA,hU,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,inner_smul_right]
    have hdx := finite_resolvent_input (d := d) (m := m) ha x hx
    have hdy := finite_resolvent_input (d := d) (m := m) ha y hy
    exact weak_creation hd hr g J hM hj fib (V x) (V y) hdx hdy i)
  intro x y
  specialize ann x y
  specialize cre x y
  simp only [WF,hA,hU,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,inner_smul_right] at ann cre
  exact ⟨ann,cre⟩

/-- Domain-coordinate action of the actual free kinetic energy. -/
theorem physical_free_component {d m a : ℝ} (ha : 0<a) (x : MatterOccupation) (z : JointOccupation) :
    (x-(a:ℂ) • physicalFreeResolvent d m ha x) z =
      (physicalFreeEnergy d m z:ℂ)*physicalFreeResolvent d m ha x z := by
  simp only [lp.coeFn_sub,lp.coeFn_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  have eq : x z=((a+physicalFreeEnergy d m z:ℝ):ℂ)*physicalFreeResolvent d m ha x z := by
    rw [shiftedDiagonal_apply,←mul_assoc,←Complex.ofReal_mul,
      mul_inv_cancel₀ (add_pos_of_pos_of_nonneg ha (physical_nonnegative d m z)).ne',
      Complex.ofReal_one,one_mul]
  nth_rw 1 [eq]
  rw [Complex.ofReal_add]
  ring

end UV.ThermalPair.Smeared.Interaction
