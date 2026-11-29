import UV.ChargedRadialCore

/-! The closed spectral form is represented by the graph of the positive
square root in radial L² times radial L². On the original smooth core the
squared norm of the second coordinate is the original Dirichlet integral. -/

noncomputable section
open MeasureTheory Set Filter Real UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped InnerProductSpace Topology ContDiff ENNReal
namespace UV.ChargedBridge

def spectralFormGraph {J : AngularCharge} (b : ChargedBasis J) : Submodule ℝ (RealRadialL2 × RealRadialL2) where
  carrier := {p | ∀ i, ⟪b.basis i,p.2⟫_ℝ = sqrt (b.energy i)*⟪b.basis i,p.1⟫_ℝ}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i
    change ⟪_,x.2+y.2⟫_ℝ = _ * ⟪_,x.1+y.1⟫_ℝ
    rw [inner_add_right,inner_add_right,hx i,hy i,mul_add]
  smul_mem' := by
    intro r x hx i
    change ⟪_,r • x.2⟫_ℝ = _ * ⟪_,r • x.1⟫_ℝ
    rw [real_inner_smul_right,real_inner_smul_right,hx i]
    ring

theorem spectral_form_graph_closed {J : AngularCharge} (b : ChargedBasis J) :
    IsClosed (spectralFormGraph b : Set (RealRadialL2 × RealRadialL2)) := by
  change IsClosed {p : RealRadialL2 × RealRadialL2 | ∀ i,
    ⟪b.basis i,p.2⟫_ℝ = sqrt (b.energy i)*⟪b.basis i,p.1⟫_ℝ}
  rw [show {p : RealRadialL2 × RealRadialL2 | ∀ i,
    ⟪b.basis i,p.2⟫_ℝ = sqrt (b.energy i)*⟪b.basis i,p.1⟫_ℝ} =
    ⋂ i, {p | ⟪b.basis i,p.2⟫_ℝ = sqrt (b.energy i)*⟪b.basis i,p.1⟫_ℝ} from Set.setOf_forall _]
  exact isClosed_iInter fun i => isClosed_eq (continuous_const.inner continuous_snd)
    (continuous_const.mul (continuous_const.inner continuous_fst))

/-- A smooth core vector has a square-root coordinate. Its norm is
determined by the Dirichlet energy of the original test. -/
theorem compact_core_lift {J : AngularCharge} (b : ChargedBasis J) (u : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hs : tsupport u ⊆ Ioo 0 1) :
    ∃ w : RealRadialL2, (regularRadial u hu.continuous,w) ∈ spectralFormGraph b ∧
      ‖w‖^2 = radialForm (J:ℤ) u := by
  let f := regularRadial u hu.continuous
  let a := fun i => sqrt (b.energy i)*⟪b.basis i,f⟫_ℝ
  have hsum := compact_core_spectral_energy J b u hu hs
  have hE (i : b.index) : 0 ≤ b.energy i :=
    (by positivity : (0:ℝ) ≤ 2+((J:ℤ):ℝ)^2).trans (b.classicalMode i).energy_floor.le
  have eq (i : b.index) : ‖a i‖^2 = b.energy i*⟪b.basis i,f⟫_ℝ^2 := by
    simp [a,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (hE i)]
  have hmem : Memℓp a 2 := by
    apply (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mpr
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,eq] using hsum.summable
  let A : lp (fun _ : b.index => ℝ) 2 := ⟨a,hmem⟩
  let w := b.basis.repr.symm A
  refine ⟨w,fun i => ?_,?_⟩
  · change ⟪b.basis i,b.basis.repr.symm A⟫_ℝ = a i
    rw [←b.basis.repr_apply_apply,b.basis.repr.apply_symm_apply]
  · change ‖b.basis.repr.symm A‖^2 = _
    rw [b.basis.repr.symm.norm_map]
    have hz := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ℝ≥0∞).toReal) A
    refine Eq.trans ?_ hsum.tsum_eq
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,show ∀ i, ‖A i‖^2 = _ from eq] using hz

def smoothCorePairs {J : AngularCharge} (b : ChargedBasis J) : Set (RealRadialL2 × RealRadialL2) :=
  {p | p ∈ spectralFormGraph b ∧ ∃ (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u),
    tsupport u ⊆ Ioo 0 1 ∧ p.1 = regularRadial u hu.continuous}

/-- It suffices to approximate each radial eigendirection by smooth core
pairs. The two Hilbert series of a point in the graph have matching
coefficients by the defining square-root equation. -/
theorem core_closure_of_eigenvectors {J : AngularCharge} (b : ChargedBasis J)
    (h : ∀ i, (b.basis i, sqrt (b.energy i) • b.basis i) ∈
      (Submodule.span ℝ (smoothCorePairs b)).topologicalClosure) :
    (Submodule.span ℝ (smoothCorePairs b)).topologicalClosure = spectralFormGraph b := by
  let S := (Submodule.span ℝ (smoothCorePairs b)).topologicalClosure
  apply le_antisymm
  · exact (Submodule.span ℝ (smoothCorePairs b)).topologicalClosure_minimal
      (Submodule.span_le.mpr fun _ hx => hx.1) (spectral_form_graph_closed b)
  · rintro ⟨x,y⟩ hxy
    have H := (b.basis.hasSum_repr x).prodMk (b.basis.hasSum_repr y)
    have hS : IsClosed (S : Set (RealRadialL2 × RealRadialL2)) := Submodule.isClosed_topologicalClosure _
    apply hS.mem_of_tendsto H
    refine Eventually.of_forall (fun s => S.sum_mem (fun i _ => ?_))
    have hi : b.basis.repr y i = sqrt (b.energy i)*b.basis.repr x i := by
      simp only [b.basis.repr_apply_apply]
      exact hxy i
    have hm := S.smul_mem (b.basis.repr x i) (h i)
    convert hm using 1
    ext1
    · rfl
    · change b.basis.repr y i • b.basis i = b.basis.repr x i • sqrt (b.energy i) • b.basis i
      rw [hi,smul_smul,mul_comm]

end UV.ChargedBridge
