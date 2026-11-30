import UV.ThermalPairInteraction

/-! Independent photon-mode and joint-occupation cutoffs of the all-mode
interaction, with explicit control in the free graph norm. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction
open Filter Real
open scoped Topology

private theorem tail_bound {ι E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ι → E} {b : ι → ℝ} {C : ℝ} (hf : Summable fun i => ‖f i‖) (hb : Summable b)
    (cap : ∀ i, ‖f i‖≤C*b i) (S : Finset ι) :
    ‖(∑' i,f i)-∑ i ∈ S,f i‖≤C*((∑' i,b i)-∑ i ∈ S,b i) := by
  classical
  let U : Set ι := (S : Set ι)ᶜ
  have a : (∑' i,f i)-∑ i ∈ S,f i = ∑' i : U,f i := by
    rw [←hf.of_norm.sum_add_tsum_compl (s:=S),add_sub_cancel_left]
  have b' : (∑' i,b i)-∑ i ∈ S,b i = ∑' i : U,b i := by
    rw [←hb.sum_add_tsum_compl (s:=S),add_sub_cancel_left]
  have ha : Summable fun i : U => ‖f i‖ := hf.subtype U
  have h : Summable fun i : U => C*b i := (hb.subtype U).mul_left C
  rw [a,b',←tsum_mul_left]
  exact (norm_tsum_le_tsum_norm ha).trans (ha.tsum_le_tsum (fun i => cap i) h)

theorem mode_tail {d r : ℝ} (hd : 0<d) (hr : 0<r) (g : ℝ)
    (J : MaxwellMode → MatterOccupation →L[ℂ] MatterOccupation) {M : ℝ} (hM : 0≤M) (hJ : ∀ j, ‖J j‖≤M)
    (S : Finset MaxwellMode) (ψ : domain d) :
    ‖operator hd hr g J hM hJ ψ-∑ j ∈ S, term hd r g J ψ j‖ ≤
      (|g/sqrt 2| *M*((∑' j,budgetWeight d r j)-∑ j ∈ S,budgetWeight d r j))*graphSize d ψ.val := by
  have h := tail_bound (term_absolute hd hr g J hM hJ ψ) (budget_summable hd hr) (term_bound hd r g J hM hJ ψ) S
  exact h.trans_eq (by ring)

theorem mode_tail_constant {d r : ℝ} (hd : 0<d) (hr : 0<r) (g M : ℝ) :
    Tendsto (fun S : Finset MaxwellMode => |g/sqrt 2| *M*((∑' j,budgetWeight d r j)-∑ j ∈ S,budgetWeight d r j)) atTop (𝓝 0) := by
  have hs := (budget_summable hd hr).hasSum
  simpa only [sub_self,mul_zero] using (Filter.Tendsto.const_mul (|g/sqrt 2| *M) ((tendsto_const_nhds (x:=∑' i,budgetWeight d r i)).sub hs))

/-- Sharp projection on any finite set of joint configurations. Both the
fermion and boson occupation supports can increase along the directed net. -/
def cut (d : ℝ) (S : Finset JointOccupation) (ψ : domain d) : domain d :=
  let v := ∑ z ∈ S, lp.single (E:=fun _ : JointOccupation => ℂ) 2 z (ψ.val z)
  ⟨v,finitePhotonEnergy_of_finite_support d v S (by
    intro z hz
    change (∑ i ∈ S, lp.single (E:=fun _ : JointOccupation => ℂ) 2 i (ψ.val i) : MatterOccupation) z=0
    simp only [lp.coeFn_sum,Finset.sum_apply]
    exact Finset.sum_eq_zero fun i hi => lp.single_apply_ne 2 i _ (fun e => hz (e ▸ hi)))⟩

theorem cut_apply (d : ℝ) (S : Finset JointOccupation) (ψ : domain d) (z : JointOccupation) :
    (cut d S ψ).val z=if z∈S then ψ.val z else 0 := by
  change (∑ i ∈ S, lp.single (E:=fun _ : JointOccupation => ℂ) 2 i (ψ.val i) : MatterOccupation) z=_
  simp only [lp.coeFn_sum,Finset.sum_apply,lp.single_apply,Pi.single_apply]
  simp

theorem graph_cut_limit (d : ℝ) (ψ : domain d) :
    Tendsto (fun S : Finset JointOccupation => graphSize d (ψ-(cut d S ψ)).val) atTop (𝓝 0) := by
  let w := fun z : JointOccupation => (1+photonEnergy d z)*‖ψ.val z‖^2
  have h := graph_weight d ψ.val ψ.property
  have sq (S : Finset JointOccupation) : graphSize d (ψ-cut d S ψ).val^2=graphSize d ψ.val^2-∑ z ∈ S,w z := by
    have q := (graph_weight d (ψ-cut d S ψ).val (ψ-cut d S ψ).property).tsum_eq.symm
    rw [q]
    have f (z : JointOccupation) : (1+photonEnergy d z)*‖(ψ-cut d S ψ).val z‖^2 =
        if z∈S then 0 else w z := by
      change _*‖ψ.val z-(cut d S ψ).val z‖^2=_
      by_cases hz : z∈S <;> simp [cut_apply,hz,w]
    simp_rw [f]
    have hsub := h.summable.sum_add_tsum_compl (s:=S)
    rw [←h.tsum_eq]
    have ex : (∑' z, if z∈S then 0 else w z)=(∑' z : ↑((S : Set JointOccupation)ᶜ : Set JointOccupation),w z) := by
      rw [tsum_subtype]; apply tsum_congr; intro z
      by_cases hz : z∈S <;> simp [Set.indicator,hz]
    rw [ex]
    change _=(∑' z,w z)-_
    exact eq_sub_of_add_eq' hsub
  have hv : Tendsto (fun S : Finset JointOccupation => graphSize d ψ.val^2-∑ z ∈ S,w z) atTop (𝓝 0) := by
    have hw : Tendsto (fun S : Finset JointOccupation => ∑ z ∈ S,w z) atTop (𝓝 (graphSize d ψ.val^2)) := h
    convert (tendsto_const_nhds (x:=graphSize d ψ.val^2)).sub hw using 1
    simp
  have hv' := hv.sqrt
  simp only [Real.sqrt_zero] at hv'
  apply hv'.congr
  intro S
  rw [←sq]
  exact sqrt_sq (sqrt_nonneg _)

theorem operator_cut_limit {d r : ℝ} (hd : 0<d) (hr : 0<r) (g : ℝ)
    (J : MaxwellMode → MatterOccupation →L[ℂ] MatterOccupation) {M : ℝ} (hM : 0≤M) (hJ : ∀ j, ‖J j‖≤M)
    (ψ : domain d) :
    Tendsto (fun S : Finset JointOccupation => operator hd hr g J hM hJ (cut d S ψ)) atTop
      (𝓝 (operator hd hr g J hM hJ ψ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hh := (graph_cut_limit d ψ).const_mul (|g/sqrt 2| *M*(∑' j,budgetWeight d r j))
  rw [mul_zero] at hh
  filter_upwards [(tendsto_order.mp hh).2 ε hε] with S hs
  rw [dist_comm,dist_eq_norm,←map_sub]
  exact (operator_bound hd hr g J hM hJ _).trans_lt hs

end UV.ThermalPair.Smeared.Interaction
