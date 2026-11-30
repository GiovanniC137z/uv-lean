import UV.ThermalDuhamelFreeBasis

/-! Decompose the actual heat-regularized magnetic insertion into its
absolutely convergent operator-norm series over transverse photon modes. -/

noncomputable section
namespace UV.ThermalPair.Smeared.Interaction
open Real Duhamel

private def singleModeInteraction {d r : ℝ} (hd : 0<d) (hr : 0<r) (g : ℝ)
    (J : MaxwellMode → Op MatterOccupation) {M : ℝ} (hM : 0≤M) (hJ : ∀ j, ‖J j‖≤M)
    (j : MaxwellMode) : domain d →ₗ[ℂ] MatterOccupation := by
  classical
  exact operator hd hr g (fun i => if i=j then J j else 0) hM (fun i => by
    by_cases e : i=j
    · simp [e,hJ j]
    · simp [e,hM])

private theorem singleModeInteraction_apply {d r : ℝ} (hd : 0<d) (hr : 0<r) (g : ℝ)
    (J : MaxwellMode → Op MatterOccupation) {M : ℝ} (hM : 0≤M) (hJ : ∀ j, ‖J j‖≤M)
    (j : MaxwellMode) (x : domain d) :
    singleModeInteraction hd hr g J hM hJ j x = term hd r g J x j := by
  classical
  change (∑' i,term hd r g (fun k => if k=j then J j else 0) x i) = _
  rw [tsum_eq_single j]
  · simp [term]
  · intro i hi
    simp [term,hi]

set_option maxHeartbeats 500000 in
/-- Resolve the graph factor itself into all physical magnetic modes, so
the same bounded mode operators are used for every positive heat time. -/
theorem occupation_graph_mode_series {d m β r : ℝ}
    (T : OccupationDynamics d m β (0 : domain d →ₗ[ℂ] MatterOccupation))
    (hd : 0<d) (hr : 0<r) (g : ℝ)
    (J : MaxwellMode → Op MatterOccupation) {M : ℝ} (hM : 0≤M) (hJ : ∀ j, ‖J j‖≤M)
    (K : Op MatterOccupation)
    (cols : ∀ i, K (T.basis i)=((sqrt (1+(T.energy i+T.cost)))⁻¹:ℝ) •
      operator hd hr g J hM hJ ⟨T.basis i,T.photon (T.eigen i).choose⟩) :
    ∃ A : MaxwellMode → Op MatterOccupation,
      Summable (fun j => ‖A j‖) ∧ (∑' j,A j)=K ∧
      ∀ j i, A j (T.basis i)=((sqrt (1+(T.energy i+T.cost)))⁻¹:ℝ) •
        term hd r g J ⟨T.basis i,T.photon (T.eigen i).choose⟩ j := by
  let C := |g/sqrt 2| *M
  let B (j : MaxwellMode) := C*budgetWeight d r j
  let W (j : MaxwellMode) := singleModeInteraction hd hr g J hM hJ j
  have bpos (j : MaxwellMode) : 0≤B j := by
    exact mul_nonneg (mul_nonneg (abs_nonneg _) hM) (by unfold budgetWeight; positivity)
  have bound (j : MaxwellMode) (v : domain d) :
      ‖W j v‖≤B j*graphSize d (v:MatterOccupation) := by
    rw [show W j v=term hd r g J v j from singleModeInteraction_apply hd hr g J hM hJ j _]
    exact (term_bound hd r g J hM hJ v j).trans_eq (by dsimp [B,C]; ring)
  have chooseMode (j : MaxwellMode) :
      ∃ A : Op MatterOccupation, ‖A‖≤sqrt 2*B j ∧
        ∀ i, A (T.basis i)=((sqrt (1+(T.energy i+T.cost)))⁻¹:ℝ) •
          term hd r g J ⟨T.basis i,T.photon (T.eigen i).choose⟩ j := by
    obtain ⟨A,norm,h,_⟩ := occupation_linear_duhamel T (bpos j) (bound j)
    exact ⟨A,norm,fun i => by rw [h i]; congr 1; exact singleModeInteraction_apply hd hr g J hM hJ j _⟩
  choose A norm hA using chooseMode
  have sm : Summable (fun j => ‖A j‖) :=
    (((budget_summable hd hr).mul_left C).mul_left (sqrt 2)).of_nonneg_of_le (fun _ => norm_nonneg _) norm
  refine ⟨A,sm,?_,hA⟩
  let R := ∑' j,A j
  have same (i : T.index) : R (T.basis i)=K (T.basis i) := by
    let x : domain d := ⟨T.basis i,T.photon (T.eigen i).choose⟩
    let c := (sqrt (1+(T.energy i+T.cost)))⁻¹
    have tsum := (ContinuousLinearMap.apply ℂ MatterOccupation (T.basis i)).map_tsum sm.of_norm
    change R (T.basis i)=∑' j,A j (T.basis i) at tsum
    rw [tsum,cols i]
    simp_rw [hA]
    exact (term_absolute hd hr g J hM hJ x).of_norm.tsum_const_smul c
  apply ContinuousLinearMap.ext
  intro x
  have p := R.hasSum (T.basis.hasSum_repr x)
  have q := K.hasSum (T.basis.hasSum_repr x)
  simp only [map_smul,same] at p
  exact p.unique (by simpa only [map_smul] using q)

/-- A mode factor specified by its graph-scaled free columns is the
same sharp interaction after free heat on every occupation vector. -/
theorem occupation_graph_mode_apply {d m β r : ℝ}
    (T : OccupationDynamics d m β (0 : domain d →ₗ[ℂ] MatterOccupation))
    (hd : 0<d) (hm : 0<m) (hβ : 0<β) (hr : 0<r) (g : ℝ)
    (J : MaxwellMode → Op MatterOccupation) {M : ℝ} (hM : 0≤M) (hJ : ∀ j, ‖J j‖≤M)
    (j : MaxwellMode) (A : Op MatterOccupation)
    (col : let U := occupationInFreeBasis T hd hm hβ
      ∀ i, A (U.basis i)=((sqrt (1+(U.energy i+U.cost)))⁻¹:ℝ) •
        term hd r g J ⟨U.basis i,U.photon (U.eigen i).choose⟩ j)
    {s : ℝ} (hs : 0<s) (x : MatterOccupation) :
    let U := occupationInFreeBasis T hd hm hβ
    ∃ hx : occupationHeat U s x ∈ domain d,
      A (occupationGraphHeat U s x)=term hd r g J ⟨occupationHeat U s x,hx⟩ j := by
  let W := singleModeInteraction hd hr g J hM hJ j
  let C := |g/sqrt 2| *M*budgetWeight d r j
  have pos : 0≤C := by dsimp [C,budgetWeight]; positivity
  have bound (v : domain d) : ‖W v‖≤C*graphSize d (v:MatterOccupation) := by
    change ‖singleModeInteraction hd hr g J hM hJ j v‖≤_
    rw [singleModeInteraction_apply]
    exact (term_bound hd r g J hM hJ v j).trans_eq (by dsimp [C]; ring)
  have entries : let U := occupationInFreeBasis T hd hm hβ
      ∀ i, A (U.basis i)=((sqrt (1+(U.energy i+U.cost)))⁻¹:ℝ) •
        W ⟨U.basis i,U.photon (U.eigen i).choose⟩ := by
    intro U i
    change _=_ • singleModeInteraction hd hr g J hM hJ j _
    rw [singleModeInteraction_apply]
    exact col i
  obtain ⟨hx,e⟩ := occupation_free_insertion T hd hm hβ W pos bound A entries hs x
  refine ⟨hx,e.trans ?_⟩
  exact singleModeInteraction_apply hd hr g J hM hJ j _

set_option maxHeartbeats 500000 in
/-- At positive time, the full physical insertion equals the absolutely
convergent sum of the individual magnetic modes as bounded operators.
Every summand comes from the actual mode interaction on the free heat image. -/
theorem occupation_mode_series {d m β r : ℝ}
    (T : OccupationDynamics d m β (0 : domain d →ₗ[ℂ] MatterOccupation))
    (hd : 0<d) (hm : 0<m) (hβ : 0<β) (hr : 0<r) (g : ℝ)
    (J : MaxwellMode → Op MatterOccupation) {M : ℝ} (hM : 0≤M) (hJ : ∀ j, ‖J j‖≤M)
    (K : Op MatterOccupation)
    (cols : let U := occupationInFreeBasis T hd hm hβ
      ∀ j, K (U.basis j)=((sqrt (1+(U.energy j+U.cost)))⁻¹:ℝ) •
        operator hd hr g J hM hJ ⟨U.basis j,U.photon (U.eigen j).choose⟩)
    {s : ℝ} (hs : 0<s) :
    let U := occupationInFreeBasis T hd hm hβ
    ∃ A : MaxwellMode → Op MatterOccupation, Summable (fun j => ‖A j‖) ∧
      (∑' j,A j)=K.comp (occupationGraphHeat U s) ∧
      ∀ x : MatterOccupation, ∃ hx : occupationHeat U s x∈domain d,
        ∀ j, A j x = term hd r g J ⟨occupationHeat U s x,hx⟩ j := by
  let U := occupationInFreeBasis T hd hm hβ
  obtain ⟨D,_,heat⟩ := occupation_heat_resolvent_factor T hd hm hβ hs
  let R := freeResolventToPhotonDomain d m (a := 1) one_pos
  let C := |g/sqrt 2| *M
  let B (j : MaxwellMode) := C*budgetWeight d r j
  let W (j : MaxwellMode) := singleModeInteraction hd hr g J hM hJ j
  have bpos (j : MaxwellMode) : 0≤B j := by
    exact mul_nonneg (mul_nonneg (abs_nonneg _) hM) (by unfold budgetWeight; positivity)
  have bound (j : MaxwellMode) (v : MatterOccupation) :
      ‖W j (R v)‖≤B j*‖v‖ := by
    rw [show W j (R v)=term hd r g J (R v) j from singleModeInteraction_apply hd hr g J hM hJ j _]
    apply (term_bound hd r g J hM hJ (R v) j).trans
    rw [show (|g/sqrt 2| *M*graphSize d (R v:MatterOccupation))*budgetWeight d r j =
      B j*graphSize d (R v:MatterOccupation) by dsimp [B,C]; ring]
    exact mul_le_mul_of_nonneg_left (occupation_resolvent_graph_norm d m v) (bpos j)
  let L (j : MaxwellMode) := ((W j).comp R).mkContinuous (B j) (bound j)
  let A := fun j => (L j).comp D
  have hA (j : MaxwellMode) : ‖A j‖≤B j*‖D‖ :=
    ((L j).opNorm_comp_le D).trans
      (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (bpos j) _) (norm_nonneg _))
  have sm : Summable (fun j => ‖A j‖) :=
    (((budget_summable hd hr).mul_left C).mul_right ‖D‖).of_nonneg_of_le
      (fun _ => norm_nonneg _) hA
  have entry (x : MatterOccupation) (j : MaxwellMode) :
      A j x=term hd r g J (R (D x)) j :=
    singleModeInteraction_apply hd hr g J hM hJ j _
  refine ⟨A,sm,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    have tsum := (ContinuousLinearMap.apply ℂ MatterOccupation x).map_tsum sm.of_norm
    change (∑' j,A j) x=∑' j,A j x at tsum
    rw [tsum]
    simp_rw [entry]
    let S := fun j : MaxwellMode => budgetWeight d r j
    have nonneg : 0≤C*(∑' j,S j) :=
      mul_nonneg (mul_nonneg (abs_nonneg _) hM) (tsum_nonneg (fun j => by unfold S budgetWeight; positivity))
    obtain ⟨hx,formula⟩ := occupation_free_insertion T hd hm hβ (operator hd hr g J hM hJ)
      nonneg (operator_bound hd hr g J hM hJ) K cols hs x
    have same : R (D x)=⟨occupationHeat U s x,hx⟩ := Subtype.ext (heat x)
    change operator hd hr g J hM hJ (R (D x))=K (occupationGraphHeat U s x)
    rw [same]
    exact formula.symm
  · intro x
    let hx : occupationHeat U s x∈domain d := heat x ▸ (R (D x)).property
    refine ⟨hx,fun j => ?_⟩
    rw [entry x j,show R (D x)=⟨occupationHeat U s x,hx⟩ from Subtype.ext (heat x)]

end UV.ThermalPair.Smeared.Interaction
