import UV.ThermalPairInteraction

/-! The concrete heat-smeared matter current is identical on every photon
occupation fiber. This remains true after integration against a spatial
mode and gives the weak commutation needed for interaction symmetry. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction
open Filter Real UV.SectorPlane MeasureTheory ContinuousLinearMap
open scoped ComplexInnerProductSpace ComplexConjugate Topology

abbrev EndOp := MatterOccupation →L[ℂ] MatterOccupation

/-- Equality of two photon slices up to a scalar is preserved. This
includes raising/lowering coefficients with their occupation square roots. -/
def Fiber (T : EndOp) : Prop :=
  ∀ (x y : MatterOccupation) (n m : MaxwellMode →₀ ℕ) (c : ℂ),
    (∀ S, x (S,n)=c*y (S,m)) → ∀ S, T x (S,n)=c*T y (S,m)

private theorem fiber_add {A B : EndOp} (hA : Fiber A) (hB : Fiber B) : Fiber (A+B) := by
  intro x y n m c h S
  change A x (S,n)+B x (S,n)=c*(A y (S,m)+B y (S,m))
  rw [hA x y n m c h,hB x y n m c h,mul_add]

private theorem fiber_smul (a : ℂ) {A : EndOp} (hA : Fiber A) : Fiber (a • A) := by
  intro x y n m c h S
  change a*A x (S,n)=c*(a*A y (S,m))
  rw [hA x y n m c h]; ring

private theorem fiber_mul {A B : EndOp} (hA : Fiber A) (hB : Fiber B) : Fiber (A*B) :=
  fun x y n m c h => hA (B x) (B y) n m c (hB x y n m c h)

private def coord (x : MatterOccupation) (z : JointOccupation) : EndOp →L[ℂ] ℂ :=
  let L : EndOp →ₗ[ℂ] ℂ := {
    toFun := fun T => T x z
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  L.mkContinuous ‖x‖ fun T => (lp.norm_apply_le_norm (p:=2) (by norm_num) (T x) z).trans
    ((T.le_opNorm x).trans_eq (mul_comm ..))

private theorem fiber_sum {ι : Type*} (F : ι → EndOp) (hs : Summable F) (hf : ∀ i, Fiber (F i)) :
    Fiber (∑' i, F i) := by
  intro x y n m c h S
  have first := (coord x (S,n)).hasSum hs.hasSum
  have second := ((coord y (S,m)).hasSum hs.hasSum).mul_left c
  apply first.unique
  exact second.congr_fun fun i => hf i x y n m c h S

private theorem fiber_finset {ι : Type*} (s : Finset ι) (F : ι → EndOp) (hf : ∀ i, Fiber (F i)) :
    Fiber (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; intro x y n m c h S; change 0=c*0; ring
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact fiber_add (hf _) ih

private theorem fiber_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : X → EndOp}
    (hf : Integrable F μ) (h : ∀ x, Fiber (F x)) : Fiber (∫ x, F x ∂μ) := by
  intro u v n m c huv S
  change coord u (S,n) (∫ x,F x ∂μ)=c*coord v (S,m) (∫ x,F x ∂μ)
  rw [←(coord u (S,n)).integral_comp_comm hf,←(coord v (S,m)).integral_comp_comm hf,←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => h x u v n m c huv S

private theorem torus_mode_fibers (a : Fin 4) (k : OrderedHopWinding) :
    Fiber (torusMode a k) ∧ Fiber (star (torusMode a k)) := by
  letI : LinearOrder PairFermionMode :=
    let embedding := Countable.exists_injective_nat PairFermionMode
    LinearOrder.lift' embedding.choose embedding.choose_spec
  unfold torusMode
  constructor
  · intro x y n m c h S
    rw [annihilator_apply,annihilator_apply,h]; ring
  · rw [star_eq_adjoint,occupation_adjoint]
    intro x y n m c h S
    rw [creator_apply,creator_apply,h]; ring

private theorem torus_field_fibers (a : Fin 4) {d V κ r : ℝ} (hd : 0<d) (hV : 0<V) (hr : 0<κ*r) (x : ChargeSpatialMomentum) :
    let T := torusField a d V κ r x
    Fiber T ∧ Fiber (star T) := by
  intro T
  let F := fun i => heatCoefficient d V κ r x i • torusMode a i
  obtain ⟨_,_,budget⟩ := ordered_torus_gaussian_shift (δ := fun _ => d) (fun _ => hd) (a:=2*κ*r) (by linarith)
  have hs := (budget 1 (by norm_num) le_rfl 0).1
  simp only [mul_one,add_zero] at hs
  have hf : Summable F := smear_summable (torus_mode_car a) (by
    simpa only [heatCoefficient_square hV] using hs.div_const V)
  change Fiber (∑' i,F i) ∧ Fiber (star (∑' i,F i))
  rw [tsum_star]
  exact ⟨fiber_sum F hf (fun i => fiber_smul _ (torus_mode_fibers a i).1),
    fiber_sum _ hf.star (fun i => by dsimp only [F]; rw [star_smul]; exact fiber_smul _ (torus_mode_fibers a i).2)⟩

private theorem torus_current_fibers {d V κ r : ℝ} (hd : 0<d) (hV : 0<V) (hr : 0<κ*r)
    (x : ChargeSpatialMomentum) (u : UnitVector ChargeSpatialMomentum) :
    let T := torusCurrent d V κ r x u
    Fiber (T+star T) := by
  intro T
  apply fiber_add
  · unfold T torusCurrent pairCreation
    apply fiber_finset
    intro i
    apply fiber_finset
    intro j
    apply fiber_smul
    apply fiber_mul (torus_field_fibers _ hd hV hr x).2 (torus_field_fibers _ hd hV hr x).2
  · unfold T torusCurrent pairCreation
    simp only [star_sum,star_smul,←ContinuousLinearMap.mul_def,star_mul,star_eq_adjoint,adjoint_adjoint]
    apply fiber_finset; intro i
    apply fiber_finset; intro j
    exact fiber_smul _ (fiber_mul (torus_field_fibers _ hd hV hr x).1 (torus_field_fibers _ hd hV hr x).1)

/-- The weak commutation identity, before summing the photon modes; both
states need only finite free Maxwell energy. -/
theorem fiber_pairing {d : ℝ} (hd : 0<d) {T : EndOp} (hT : Fiber T) (x y : domain d) (j : MaxwellMode) :
    ⟪creation hd x x.property j,T y⟫=⟪x.val,T (photonAnnihilationRow hd y y.property j)⟫ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum,
    ←(raise_injective j).tsum_eq (f:=fun z => inner ℂ (creation hd x x.property j z) (T y z)) (fun z hz => ?_)]
  · apply tsum_congr
    rintro ⟨S,n⟩
    have h := hT (photonAnnihilationRow hd y y.property j) y n (n+Finsupp.single j 1) (sqrt ((n j:ℝ)+1):ℂ)
      (fun s => photonAnnihilationRow_apply ..) S
    change inner ℂ (creationEntry j x (raise j (S,n))) (T y (raise j (S,n)))=_
    rw [h]
    simp [creationEntry,raise,lower,RCLike.inner_apply,mul_left_comm,mul_comm]
  · by_contra h
    apply hz
    have hn : z.2 j=0 := by_contra fun h' => h ⟨lower j z,raise_lower j z h'⟩
    change inner ℂ (creationEntry j x z) (T y z)=0
    simp [creationEntry,hn]

private theorem term_symmetric {d : ℝ} (hd : 0<d) (r g : ℝ) (J : MaxwellMode → EndOp)
    (hJ : ∀ j, Fiber (J j) ∧ Fiber (star (J j))) (x y : domain d) (j : MaxwellMode) :
    ⟪term hd r g J x j,y.val⟫=⟪x.val,term hd r g J y j⟫ := by
  have first (u v : domain d) : ⟪J j (creation hd u u.property j),v.val⟫=⟪u.val,(J j).adjoint (photonAnnihilationRow hd v v.property j)⟫ :=
    (adjoint_inner_right (J j) _ _).symm.trans (fiber_pairing hd (hJ j).2 u v j)
  have second := congrArg conj (first y x)
  simp only [inner_conj_symm] at second
  simp only [term,inner_smul_left,inner_smul_right,Complex.conj_ofReal,inner_add_left,inner_add_right]
  rw [first x y,←second,add_comm ⟪x.val,_⟫]

theorem operator_symmetric {d r : ℝ} (hd : 0<d) (hr : 0<r) (g : ℝ) (J : MaxwellMode → EndOp)
    {M : ℝ} (hM : 0≤M) (hj : ∀ j, ‖J j‖≤M) (fib : ∀ j, Fiber (J j) ∧ Fiber (star (J j))) (x y : domain d) :
    ⟪operator hd hr g J hM hj x,y.val⟫=⟪x.val,operator hd hr g J hM hj y⟫ := by
  change ⟪∑' j,term hd r g J x j,y.val⟫=⟪x.val,∑' j,term hd r g J y j⟫
  have left := ((innerSL ℂ y.val).hasSum (term_absolute hd hr g J hM hj x).of_norm.hasSum).star
  have right := (innerSL ℂ x.val).hasSum (term_absolute hd hr g J hM hj y).of_norm.hasSum
  simp only [innerSL_apply,Complex.star_def,inner_conj_symm] at left right
  exact left.unique (right.congr_fun (fun j => term_symmetric hd r g J fib x y j))

section Projected
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

def current (d V κ r : ℝ) (p : ChargeSpatialMomentum) (u : UnitVector ChargeSpatialMomentum) : EndOp :=
  let T := torusCurrent d V κ r p u
  T+star T

def currentBound (d V κ r : ℝ) := sqrt (32*(heatCAR d V κ r)^2)

private theorem current_norm_le {d V κ r : ℝ} (hd : 0<d) (hV : 0<V) (hr : 0<κ*r)
    (p : ChargeSpatialMomentum) (u : UnitVector ChargeSpatialMomentum) :
    ‖current d V κ r p u‖ ≤ currentBound d V κ r := by
  apply le_sqrt_of_sq_le
  exact current_norm u _ _ (div_nonneg (tsum_nonneg fun _ => (exp_pos _).le) hV.le)
    (fun i => torus_field_car (i.castAdd 2) hd hV hr p) (fun i => torus_field_car (Fin.natAdd 2 i) hd hV hr p)

private abbrev ProbeSpace := ChargeSpatialMomentum × UnitVector ChargeSpatialMomentum

private theorem continuous_current_measurable {f : ProbeSpace → EndOp} (h : Continuous f) :
    StronglyMeasurable f := by
  letI : SecondCountableTopology (UnitVector ChargeSpatialMomentum) :=
    TopologicalSpace.Subtype.secondCountableTopology {v : ChargeSpatialMomentum | ‖v‖=1}
  letI : SecondCountableTopologyEither ProbeSpace EndOp := ⟨Or.inl inferInstance⟩
  exact h.stronglyMeasurable

private theorem measurable_sum_adjoint {f : ProbeSpace → EndOp} (h : StronglyMeasurable f)
    {p : X → ChargeSpatialMomentum} {u : X → UnitVector ChargeSpatialMomentum}
    (hp : Measurable p) (hu : Measurable u) :
    StronglyMeasurable (fun x => f (p x,u x)+star (f (p x,u x))) := by
  exact (h.add h.star).comp_measurable (hp.prodMk hu)

private theorem current_measurable {d V κ r : ℝ} (hd : 0<d) (hV : 0<V) (hr : 0<κ*r)
    {p : X → ChargeSpatialMomentum} {u : X → UnitVector ChargeSpatialMomentum}
    (hp : Measurable p) (hu : Measurable u) :
    StronglyMeasurable (fun x => current d V κ r (p x) (u x)) :=
  measurable_sum_adjoint (continuous_current_measurable (torus_current_continuous hd hV hr)) hp hu

/-- The projected current is a Bochner integral in operator norm. Its
action on a state is precisely the original Fourier projection. -/
def projection (d V κ r : ℝ) (p : X → ChargeSpatialMomentum) (u : X → UnitVector ChargeSpatialMomentum)
    (v : Lp ℂ 2 μ) : EndOp := ∫ x, conj (v x) • current d V κ r (p x) (u x) ∂μ

theorem integral_projection {d V κ r : ℝ} (hd : 0<d) (hV : 0<V) (hr : 0<κ*r)
    {p : X → ChargeSpatialMomentum} {u : X → UnitVector ChargeSpatialMomentum}
    (hp : Measurable p) (hu : Measurable u) (v : Lp ℂ 2 μ) :
    Integrable (fun x => conj (v x) • current d V κ r (p x) (u x)) μ := by
  have hv := memLp_one_iff_integrable.mp ((Lp.memLp v).mono_exponent (by norm_num : (1:ENNReal)≤2))
  refine (hv.norm.mul_const (currentBound d V κ r)).mono' ((Lp.aestronglyMeasurable v).star.smul
    (current_measurable hd hV hr hp hu).aestronglyMeasurable) ?_
  apply ae_of_all
  intro x
  change ‖conj (v x) • current d V κ r (p x) (u x)‖≤‖v x‖*currentBound d V κ r
  rw [norm_smul,RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_left (current_norm_le hd hV hr ..) (norm_nonneg _)

theorem projection_apply {d V κ r : ℝ} (hd : 0<d) (hV : 0<V) (hr : 0<κ*r)
    {p : X → ChargeSpatialMomentum} {u : X → UnitVector ChargeSpatialMomentum}
    (hp : Measurable p) (hu : Measurable u) (v : Lp ℂ 2 μ) (ψ : MatterOccupation) :
    projection d V κ r p u v ψ = currentMode v (fun x => current d V κ r (p x) (u x) ψ) := by
  exact integral_apply (integral_projection hd hV hr hp hu v) ψ

theorem projection_norm {d V κ r : ℝ} (hd : 0<d) (hV : 0<V) (hr : 0<κ*r)
    {p : X → ChargeSpatialMomentum} {u : X → UnitVector ChargeSpatialMomentum}
    (v : Lp ℂ 2 μ) (hv : ‖v‖=1) :
    ‖projection d V κ r p u v‖ ≤ (μ.real Set.univ+1)*currentBound d V κ r := by
  have vi := memLp_one_iff_integrable.mp ((Lp.memLp v).mono_exponent (by norm_num : (1:ENNReal)≤2))
  have vp : Integrable (fun x => ‖v x‖^2) μ := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have v2 := WilsonKernel.l2_norm_square (μ:=μ) v
  rw [hv,one_pow] at v2
  have cap : (∫ x, ‖v x‖ ∂μ)≤μ.real Set.univ+1 := calc
    _ ≤ ∫ x, (1:ℝ)+‖v x‖^2 ∂μ :=
      integral_mono_ae vi.norm ((integrable_const 1).add vp) (ae_of_all _ fun x => by nlinarith [sq_nonneg (‖v x‖-1)])
    _ = _ := by rw [integral_add (integrable_const 1) vp,integral_const,←v2]; simp
  apply (norm_integral_le_of_norm_le (vi.norm.mul_const (currentBound d V κ r)) (ae_of_all _ fun x => ?_)).trans ?_
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right cap (sqrt_nonneg _)
  · change ‖conj (v x) • current d V κ r (p x) (u x)‖≤‖v x‖*currentBound d V κ r
    rw [norm_smul,RCLike.norm_conj]; exact mul_le_mul_of_nonneg_left (current_norm_le hd hV hr ..) (norm_nonneg _)

theorem projection_fibers {d V κ r : ℝ} (hd : 0<d) (hV : 0<V) (hr : 0<κ*r)
    {p : X → ChargeSpatialMomentum} {u : X → UnitVector ChargeSpatialMomentum}
    (hp : Measurable p) (hu : Measurable u) (v : Lp ℂ 2 μ) :
    Fiber (projection d V κ r p u v) ∧ Fiber (star (projection d V κ r p u v)) := by
  have hi := integral_projection hd hV hr hp hu v
  refine ⟨fiber_integral hi (fun x => fiber_smul _ (torus_current_fibers hd hV hr (p x) (u x))),?_⟩
  let A : EndOp →L⋆[ℂ] EndOp := adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  change Fiber (A (∫ x, conj (v x) • current d V κ r (p x) (u x) ∂μ))
  rw [←integral_comp_commSL (L:=A) (by intro b c; simp) hi]
  apply fiber_integral (A.integrable_comp hi)
  intro x
  change Fiber (star (conj (v x) • (torusCurrent d V κ r (p x) (u x)+star (torusCurrent d V κ r (p x) (u x)))))
  rw [star_smul,star_add,star_star,add_comm]
  exact fiber_smul _ (torus_current_fibers hd hV hr (p x) (u x))

end Projected

end UV.ThermalPair.Smeared.Interaction
