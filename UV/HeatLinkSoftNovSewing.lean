import UV.HeatLinkPhotonSampling
import UV.ContinueWilsonJointTraces

/-! Continuum four-momentum estimates for the common-sink chart. Each
component of closed vertices has at least two attachments to open chains.
The total transfer may be zero and can depend on other integration variables. -/
noncomputable section
namespace UV.HeatLinkMarks
open MeasureTheory Real Set Filter
open scoped ENNReal

/-- One soft endpoint against a four-dimensional massless photon. -/
def mixedEdge (a : ℝ) (q : OSFourSpace) : ℝ := exp (-(2*a*‖q‖))/‖q‖

private theorem mixed_nonneg (a : ℝ) (q : OSFourSpace) : 0≤mixedEdge a q := by
  unfold mixedEdge
  positivity

theorem continuum_soft_edge_budgets {a : ℝ} (ha : 0<a) :
    Integrable (photon a) ∧ Integrable (mixedEdge a) ∧ MemLp (mixedEdge a) 2 volume ∧
      Integrable (fun q : OSFourSpace => exp (-(2*a*‖q‖))) := by
  have radial (j : ℕ) (hj : j≤2) {c : ℝ} (hc : 0<c) :
      Integrable (fun q : OSFourSpace => exp (-(c*‖q‖))/‖q‖^j) := by
    apply (integrable_fun_norm_addHaar (E:=OSFourSpace) volume (f:=fun y => exp (-(c*y))/y^j)).mpr
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=(1:ℝ)) (s:=((3-j:ℕ):ℝ)) (b:=c)
      (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)) le_rfl hc
    apply h.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hpos : 0<x := hx
    simp only [finrank_euclideanSpace_fin,Nat.reduceSub,smul_eq_mul,rpow_one,rpow_natCast]
    rw [←mul_div_assoc,eq_div_iff (pow_ne_zero j hpos.ne')]
    rw [neg_mul]
    calc x^(3-j)*exp (-(c*x))*x^j = x^(3-j+j)*exp (-(c*x)) := by rw [pow_add]; ring
         _ = _ := by rw [Nat.sub_add_cancel (by omega : j≤3)]
  have hm : Measurable (mixedEdge a) := by unfold mixedEdge; fun_prop
  refine ⟨radial 2 le_rfl (by positivity),by simpa only [mixedEdge,pow_one] using radial 1 (by decide) (c:=2*a) (by positivity),?_,?_⟩
  · apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    have eq (q : OSFourSpace) : mixedEdge a q^2=exp (-((4*a)*‖q‖))/‖q‖^2 := by
      rw [mixedEdge,div_pow,←Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    simp_rw [eq]
    exact radial 2 le_rfl (by positivity)
  · simpa only [pow_zero,div_one] using radial 0 (by decide) (c:=2*a) (by positivity)

/-- A component with exactly two mixed endpoints has a finite convolution
at every prescribed total transfer, with the same bound at zero. -/
theorem mixed_pair_budget {a : ℝ} (ha : 0<a) (Q : OSFourSpace) :
    let g := mixedEdge a
    Integrable (fun k => g k*g (Q-k)) ∧
      (∫ k,g k*g (Q-k))≤∫ k,g k^2 := by
  intro g
  have mem : MemLp g 2 volume := (continuum_soft_edge_budgets ha).2.2.1
  have sq := mem.integrable_sq
  have mp := (volume : Measure OSFourSpace).measurePreserving_sub_left Q
  have mem' := mem.comp_measurePreserving mp
  have hi : Integrable (fun k => g k*g (Q-k)) := mem.integrable_mul mem'
  have sq' : Integrable (fun k => g (Q-k)^2) := mp.integrable_comp_of_integrable sq
  have hle (k) : g k*g (Q-k)≤(g k^2+g (Q-k)^2)/2 := by nlinarith [sq_nonneg (g k-g (Q-k))]
  refine ⟨hi,(integral_mono hi ((sq.add sq').div_const 2) hle).trans_eq ?_⟩
  rw [integral_div]
  simp only [Pi.add_apply]
  rw [integral_add sq sq',integral_sub_left_eq_self (fun k => g k^2)]
  ring

/-- After solving the component's conservation equation, n+2 mixed
endpoints leave n+1 independent four-momenta. -/
def mixedComponent (a : ℝ) {n : ℕ} (Q : OSFourSpace) (z : (Fin n→OSFourSpace)×OSFourSpace) : ℝ :=
  (∏ i,mixedEdge a (z.1 i)) * (mixedEdge a z.2 * mixedEdge a ((Q-∑ i,z.1 i)-z.2))

theorem mixed_component_budget {a : ℝ} (ha : 0<a) (n : ℕ) (Q : OSFourSpace) :
    Integrable (mixedComponent a (n:=n) Q) ∧
      (∫ z,mixedComponent a (n:=n) Q z)≤(∫ k,mixedEdge a k)^n * ∫ k,mixedEdge a k^2 := by
  let g := mixedEdge a
  let f := fun q : Fin n→OSFourSpace => ∏ i,g (q i)
  have fm : Measurable (mixedComponent a (n:=n) Q) := by unfold mixedComponent mixedEdge; fun_prop
  have pos (z : (Fin n→OSFourSpace)×OSFourSpace) : 0≤mixedComponent a Q z :=
    mul_nonneg (Finset.prod_nonneg fun i _ => mixed_nonneg ..) (mul_nonneg (mixed_nonneg ..) (mixed_nonneg ..))
  have fn (q) : 0≤f q := Finset.prod_nonneg (fun i _ => mixed_nonneg ..)
  have fi : Integrable f := Integrable.fintype_prod (fun _ : Fin n => (continuum_soft_edge_budgets ha).2.1)
  let C := ∫ k,g k^2
  have point (q : Fin n→OSFourSpace) : Integrable (fun k => mixedComponent a Q (q,k)) :=
    (mixed_pair_budget ha (Q-∑ i,q i)).1.const_mul (f q)
  have bd (q : Fin n→OSFourSpace) : (∫ k,‖mixedComponent a Q (q,k)‖)≤ f q*C := by
    simp_rw [Real.norm_of_nonneg (pos _)]
    change (∫ k,f q*(g k*g ((Q-∑ i,q i)-k)))≤_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (mixed_pair_budget ha _).2 (fn q)
  have I : Integrable (mixedComponent a (n:=n) Q) := by
    apply (integrable_prod_iff fm.aestronglyMeasurable).mpr
    refine ⟨.of_forall point,(fi.mul_const C).mono' fm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_⟩
    exact .of_forall fun q => (Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)).le.trans (bd q)
  refine ⟨I,?_⟩
  calc
    _ = ∫ z,‖mixedComponent a (n:=n) Q z‖ := by simp_rw [Real.norm_of_nonneg (pos _)]
    _ = _ := integral_prod _ I.norm
    _ ≤ ∫ q,f q*C := integral_mono I.integral_norm_prod_left (fi.mul_const _) bd
    _ = _ := by rw [integral_mul_const,integral_fintype_prod_volume_eq_pow g,Fintype.card_fin]

/-- Many closed components can depend on the same outside momenta. The
bound is uniform in the measurable total carried by each component. -/
theorem mixed_components_sewing {Z V : Type*} [MeasurableSpace Z] [Fintype V]
    (μ : Measure Z) [SFinite μ] {w : Z → ℂ} (hm : Measurable w) (hw : Integrable w μ)
    {a : ℝ} (ha : 0<a) (n : V → ℕ) (Q : V → Z → OSFourSpace) (hq : ∀ v, Measurable (Q v)) :
    let F := fun v z (p : (Fin (n v) → OSFourSpace) × OSFourSpace) =>
      ((mixedComponent a (Q v z) p : ℝ) : ℂ)
    let ν := Measure.pi (fun v => (volume : Measure ((Fin (n v) → OSFourSpace) × OSFourSpace)))
    Integrable (wilsonJointFactors w F) (μ.prod ν) ∧
      (∫ t, ‖wilsonJointFactors w F t‖ ∂μ.prod ν) ≤ (∫ z, ‖w z‖ ∂μ) *
        ∏ v, (∫ k, mixedEdge a k)^(n v) * ∫ k, mixedEdge a k^2 := by
  intro F ν
  apply wilson_joint_factors_bound μ hm hw
  · intro v
    dsimp [F,mixedComponent,mixedEdge]
    fun_prop (disch := assumption)
  · intro v z
    exact (mixed_component_budget ha (n v) (Q v z)).1.ofReal
  · intro v z
    have pos (p : (Fin (n v) → OSFourSpace) × OSFourSpace) : 0 ≤ mixedComponent a (Q v z) p :=
      mul_nonneg (Finset.prod_nonneg fun i _ => mixed_nonneg ..)
        (mul_nonneg (mixed_nonneg ..) (mixed_nonneg ..))
    simp only [F,Complex.norm_real,Real.norm_of_nonneg (pos _)]
    exact (mixed_component_budget ha (n v) (Q v z)).2

end UV.HeatLinkMarks
