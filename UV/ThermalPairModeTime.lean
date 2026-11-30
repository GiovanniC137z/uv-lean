import UV.ThermalPairModeTrace

/-! Absolute time integration of the mode expansion on the positive
Duhamel simplex. One reserved heat interval pays for the whole trace
before the independent mode costs are summed. -/

noncomputable section
namespace UV.ThermalPair.Smeared
open Real Set MeasureTheory Duhamel Filter
open scoped ComplexInnerProductSpace

set_option maxHeartbeats 1000000 in
/-- At each finite order, the mode-resolved trace of the free coefficient
is absolutely summable after integrating the whole time simplex. -/
theorem occupation_coefficient_mode_integral {ι : Type*} [Countable ι] {d m β : ℝ}
    (T : OccupationDynamics d m β (0 : Interaction.domain d →ₗ[ℂ] MatterOccupation))
    (hd : 0<d) (hm : 0<m) (hβ : 0<β)
    (A : ι → Op MatterOccupation) (hA : Summable (fun j => ‖A j‖)) (n : ℕ) :
    let U := occupationInFreeBasis T hd hm hβ
    let Q := fun s => (∑' j,A j).comp (occupationGraphHeat U s)
    let F := fun (a : Fin n → ι) (u : Fin n → ℝ) =>
      diagonalTrace U.basis (occupationHeat U (β-∑ i,u i)*
        word (fun i => (A (a i)).comp (occupationGraphHeat U (u i))))
    Summable (fun a => ∫ u in simplex n β, ‖F a u‖) ∧
      (∫ u in simplex n β, diagonalTrace U.basis (insertionWord Q (occupationHeat U) β u)) =
        ∑' a, ∫ u in simplex n β, F a u := by
  classical
  letI : MeasurableSpace ι := ⊤
  letI : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  letI : Nontrivial MatterOccupation := by
    let z : JointOccupation := (∅,0)
    refine ⟨⟨lp.single 2 z 1,0,?_⟩⟩
    intro h
    have e := congrArg (fun x : MatterOccupation => x z) h
    simp only [lp.single_apply,Pi.single_eq_same,lp.coeFn_zero,Pi.zero_apply,one_ne_zero] at e
  intro U Q F
  letI : Countable U.index := U.countable
  let μ : Measure (Fin n → ℝ) := volume.restrict (simplex n β)
  let M (j : ι) : Op MatterOccupation := ((‖A j‖⁻¹:ℝ):ℂ) • A j
  let f (j : ι) (s : ℝ) := (M j).comp (occupationGraphHeat U s)
  let S := occupationHeat U
  let C := exp (β*U.cost)
  let τ := reserve n β
  let Z := ∑' j, exp (-τ*U.energy j)
  let B (u : Fin n → ℝ) := Z*C^(n+1)*(∏ i, short (u i))
  let w (a : Fin n → ι) : ℝ := ∏ i, ‖A (a i)‖
  let L (a : Fin n → ι) (u : Fin n → ℝ) :=
    S (β-∑ i,u i)*word (fun i => f (a i) (u i))
  have hab (j : ι) : ‖M j‖≤1 := by
    dsimp only [M]
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    by_cases hj : ‖A j‖=0
    · simp [hj]
    · rw [inv_mul_cancel₀ hj]
  have scale (j : ι) : (‖A j‖:ℂ) • M j = A j := by
    by_cases h : ‖A j‖=0
    · rw [h,Complex.ofReal_zero,zero_smul]
      exact (norm_eq_zero.mp h).symm
    · dsimp only [M]
      rw [smul_smul,←Complex.ofReal_mul,mul_inv_cancel₀ h,Complex.ofReal_one,one_smul]
  have wp (a : Fin n → ι) : 0≤w a := Finset.prod_nonneg (fun i _ => norm_nonneg (A (a i)))
  have sw : Summable w := wilson_summable_product (g := fun (_ : Fin n) j => ‖A j‖)
    (fun _ j => norm_nonneg (A j)) (fun _ => hA)
  have habs (a : Fin n → ι) (u : Fin n → ℝ) :
      F a u=(w a:ℂ)*diagonalTrace U.basis (L a u) := by
    have e (i : Fin n) :
        (A (a i)).comp (occupationGraphHeat U (u i)) =
          (‖A (a i)‖:ℂ) • f (a i) (u i) := by
      have eq := congrArg (fun R : Op MatterOccupation => R.comp (occupationGraphHeat U (u i))) (scale (a i))
      simpa only [f,ContinuousLinearMap.smul_comp] using eq.symm
    change diagonalTrace U.basis (S (β-∑ i,u i)*word
      (fun i => (A (a i)).comp (occupationGraphHeat U (u i))))=_
    rw [show (fun i => (A (a i)).comp (occupationGraphHeat U (u i))) =
      (fun i => (‖A (a i)‖:ℂ) • f (a i) (u i)) from funext e, word_smul,
      ←Complex.ofReal_prod,mul_smul_comm]
    simp only [diagonalTrace,ContinuousLinearMap.smul_apply,inner_smul_right,tsum_mul_left,w,L]
  have Cpos : 0≤C := (exp_pos _).le
  have Zpos : 0≤Z := tsum_nonneg (fun _ => (exp_pos _).le)
  have τpos : 0<τ := by dsimp [τ,reserve]; positivity
  have gibbs {s : ℝ} (hs : 0<s) : Summable (fun i : U.index => exp (-s*U.energy i)) := by
    change Summable (fun i : FreeOccupation => CARTrace.boltzmann s d m (freeOccupationEquiv.symm i))
    exact freeOccupationEquiv.symm.summable_iff.mpr (CARTrace.boltzmann_summable hs hd hm)
  have heatNuclear {s : ℝ} (hs : 0<s) :
      NuclearCost U.index (S s) (∑' j, exp (-s*U.energy j)) :=
    heat_nuclear U.basis (S s) U.energy s
      (spectralHeat_eigen U.basis U.energy U.cost_nonnegative U.energy_lower hs.le) (gibbs hs)
  have snorm (s : ℝ) (hs : 0<s) (hb : s≤β) : ‖S s‖≤C :=
    spectralHeat_norm U.basis U.energy U.cost_nonnegative U.energy_lower hs.le hb
  have qnorm (j : ι) (s : ℝ) (hs : 0<s) (hb : s≤β) : ‖f j s‖≤C*(1+(sqrt s)⁻¹) := by
    apply ((M j).opNorm_comp_le _).trans
    exact (mul_le_mul (hab j)
      (graphSpectralHeat_norm U.basis U.energy U.cost_nonnegative U.energy_lower hs hb) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have scut (s : ℝ) (hs : 0<s) (_hb : s+τ≤β) :
      NuclearCost U.index (S (s+τ)) (Z*‖S s‖) := by
    have e : S (s+τ) = S s*S τ :=
      spectralHeat_add U.basis U.energy U.cost_nonnegative U.energy_lower hs.le τpos.le
    rw [e]
    simpa only [mul_one,norm_one,mul_comm Z] using (heatNuclear τpos).sandwich (S s) 1
  have qcut (j : ι) (s : ℝ) (hs : 0<s) (_hb : s+τ≤β) :
      NuclearCost U.index (f j (s+τ)) (Z*‖f j s‖) := by
    have e : f j (s+τ)=f j s*S τ := by
      change (M j).comp (graphSpectralHeat U.basis U.energy U.cost (s+τ)) = _
      rw [graphSpectralHeat_add U.basis U.energy U.cost_nonnegative U.energy_lower hs τpos.le]
      rfl
    rw [e]
    simpa only [mul_one,norm_one,mul_comm Z] using (heatNuclear τpos).sandwich (f j s) 1
  have bn (a : Fin n → ι) (u : Fin n → ℝ) (hu : u∈simplex n β) :
      Summable (fun j => ‖⟪U.basis j,L a u (U.basis j)⟫‖) ∧
      (∑' j, ‖⟪U.basis j,L a u (U.basis j)⟫‖)≤B u := by
    obtain ⟨J,h⟩ := indexed_insertionWord_nuclear (ι := U.index) (κ := U.index) hβ Cpos Zpos
      (Q := fun i => f (a i)) (S := S) (fun i => qnorm (a i)) snorm (fun i => qcut (a i)) scut hu
    exact h.diagonal U.basis
  have hB : Integrable B μ := (simplex_short_integrable n hβ).const_mul (Z*C^(n+1))
  have mem : ∀ᵐ u ∂μ, u∈simplex n β := ae_restrict_mem (simplex_measurable n β)
  have hi (a : Fin n → ι) : Integrable (F a) μ ∧
      (∫ u, ‖F a u‖ ∂μ)≤w a*(∫ u,B u ∂μ) := by
    have cont : ContinuousOn (L a) (simplex n β) := by
      apply ContinuousOn.mul
      · intro u hu
        have hgap : ContinuousAt (fun v : Fin n → ℝ => β-∑ i,v i) u := by fun_prop
        have ht := spectralHeat_continuousAt U.basis U.energy U.cost_nonnegative U.energy_lower
          (sub_pos.mpr hu.2)
        exact (ContinuousAt.comp_of_eq ht hgap rfl).continuousWithinAt
      · apply word_continuousOn (fun (i : Fin n) (u : Fin n → ℝ) => f (a i) (u i))
        intro i
        apply continuousOn_const.clm_comp
        intro u hu
        have hgap : ContinuousAt (fun v : Fin n → ℝ => v i) u := (continuous_apply i).continuousAt
        have ht := graphSpectralHeat_continuousAt U.basis U.energy U.cost_nonnegative U.energy_lower (hu.1 i)
        exact (ContinuousAt.comp_of_eq ht hgap rfl).continuousWithinAt
    have meas : AEStronglyMeasurable (fun u => diagonalTrace U.basis (L a u)) μ := by
      apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset U.index))
        (f := fun D u => ∑ j ∈ D, ⟪U.basis j,L a u (U.basis j)⟫)
      · intro D
        apply D.aestronglyMeasurable_fun_sum
        intro j _
        let v := (innerSL ℂ (U.basis j)).comp (ContinuousLinearMap.apply ℂ MatterOccupation (U.basis j))
        exact (v.continuous.comp_continuousOn cont).aestronglyMeasurable (simplex_measurable n β)
      · filter_upwards [mem] with u hu
        exact (bn a u hu).1.of_norm.hasSum
    have mf : AEStronglyMeasurable (F a) μ := by
      rw [funext (habs a)]
      exact aestronglyMeasurable_const.mul meas
    have bound : ∀ᵐ u ∂μ, ‖F a u‖≤w a*B u := by
      filter_upwards [mem] with u hu
      rw [habs,norm_mul,Complex.norm_real,Real.norm_of_nonneg (wp a)]
      exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm (bn a u hu).1).trans (bn a u hu).2) (wp a)
    have integ := (hB.const_mul (w a)).mono' mf bound
    refine ⟨integ,?_⟩
    rw [←integral_const_mul]
    exact integral_mono_ae integ.norm (hB.const_mul _) bound
  have sm : Summable (fun a => ∫ u, ‖F a u‖ ∂μ) :=
    (sw.mul_right (∫ u,B u ∂μ)).of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (fun a => (hi a).2)
  refine ⟨sm,?_⟩
  rw [integral_tsum_of_summable_integral_norm (fun a => (hi a).1) sm]
  apply integral_congr_ae
  filter_upwards [mem] with u hu
  let G (i : Fin n) (j : ι) := (A j).comp (occupationGraphHeat U (u i))
  have sG (i : Fin n) : Summable (fun j => ‖G i j‖) :=
    (hA.mul_right ‖occupationGraphHeat U (u i)‖).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun j => (A j).opNorm_comp_le _)
  have sumG (i : Fin n) : (∑' j,G i j)=Q (u i) :=
    (((ContinuousLinearMap.mul ℂ (Op MatterOccupation)).flip (occupationGraphHeat U (u i))).map_tsum hA.of_norm).symm
  have eq := (nuclear_word_mode_sum (heatNuclear (sub_pos.mpr hu.2)) U.basis G sG).2
  simp_rw [sumG] at eq
  exact eq

/-- The real magnetic interaction realizes the mode sum of every free
thermal coefficient with the same mode factors at all times and orders. -/
theorem occupation_physical_mode_integral {d m β r : ℝ}
    (T : OccupationDynamics d m β (0 : Interaction.domain d →ₗ[ℂ] MatterOccupation))
    (hd : 0<d) (hm : 0<m) (hβ : 0<β) (hr : 0<r) (g : ℝ)
    (J : MaxwellMode → Op MatterOccupation) {M : ℝ} (hM : 0≤M) (hJ : ∀ j, ‖J j‖≤M)
    (K : Op MatterOccupation)
    (cols : let U := occupationInFreeBasis T hd hm hβ
      ∀ i, K (U.basis i)=((sqrt (1+(U.energy i+U.cost)))⁻¹:ℝ) •
        Interaction.operator hd hr g J hM hJ ⟨U.basis i,U.photon (U.eigen i).choose⟩) :
    let U := occupationInFreeBasis T hd hm hβ
    let Q := fun s => K.comp (occupationGraphHeat U s)
    ∃ A : MaxwellMode → Op MatterOccupation,
      (∀ j i, A j (U.basis i)=((sqrt (1+(U.energy i+U.cost)))⁻¹:ℝ) •
        Interaction.term hd r g J ⟨U.basis i,U.photon (U.eigen i).choose⟩ j) ∧
      ∀ n,
        let F := fun (a : Fin n → MaxwellMode) (u : Fin n → ℝ) =>
          diagonalTrace U.basis (occupationHeat U (β-∑ i,u i)*
            word (fun i => (A (a i)).comp (occupationGraphHeat U (u i))))
        Summable (fun a => ∫ u in simplex n β, ‖F a u‖) ∧
          (∫ u in simplex n β, diagonalTrace U.basis (insertionWord Q (occupationHeat U) β u)) =
            ∑' a, ∫ u in simplex n β, F a u := by
  intro U Q
  obtain ⟨A,sm,sum,col⟩ := Interaction.occupation_graph_mode_series U hd hr g J hM hJ K cols
  refine ⟨A,col,fun n => ?_⟩
  simpa only [sum] using occupation_coefficient_mode_integral T hd hm hβ A sm n

end UV.ThermalPair.Smeared
