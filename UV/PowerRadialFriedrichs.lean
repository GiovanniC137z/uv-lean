import UV.PowerRadialChart

/-! The endpoint cutoffs converge in the energy of the original angular
form for every real d>1. No trace or ODE assumptions on a ground profile
are supplied by the caller. -/
noncomputable section
open MeasureTheory Real Set Filter UV.WeightedRadial UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.ExpandedRadialOperator (radialCutoff_smooth radialCutoff_tsupport)
open scoped Topology
namespace UV.HeatLinkGround

private theorem power_potential_nonneg {d q r : ℝ} (hd : 1<d) (hq : 1≤q) (hr : r∈Ioo (0:ℝ) 1) :
    0≤potential d q r := by
  have h := rpow_le_rpow_of_exponent_ge hr.1 hr.2.le hd.le
  rw [rpow_one] at h
  have hp := rpow_pos_of_pos hr.1 d
  have hrq := sq_le_sq' (by linarith [hr.1]) h
  have hq2 : 1≤q^2 := one_le_pow₀ hq
  have comp : 1/r^2 ≤ q^2/(r^d)^2 :=
    div_le_div₀ (sq_nonneg q) hq2 (sq_pos_of_pos hp) hrq
  unfold potential
  have hv : -(1/r^2) ≤ d*(d-2)/(4*r^2) := by
    rw [←neg_div,show d*(d-2)/(4*r^2)= (d*(d-2)/4)/r^2 by ring]
    apply div_le_div_of_nonneg_right _ (sq_nonneg r)
    nlinarith [sq_nonneg (d-1)]
  linarith

private theorem dirichlet_tent {E : ℝ} {V : ℝ→ℝ} (pos : ∀ r∈Ioo (0:ℝ) 1, 0≤V r) {u g : ℝ → ℝ}
    (hU : ContinuousOn u (Icc 0 1)) (hz : u 0 = 0) (h₁ : u 1 = 0)
    (hu : ∀ x ∈ Ioo 0 1, HasDerivAt u (g x) x)
    (hg : ∀ x ∈ Ioo 0 1, HasDerivAt g ((V x-E)*u x) x) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Icc (0:ℝ) 1, |u r| ≤ C*(r*(1-r)) := by
  obtain ⟨a,_,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hU.abs
  let C := |E| * |u a|+1
  have hC : 0 < C := by dsimp [C]; positivity
  have H (v w : ℝ → ℝ) (hv : ContinuousOn v (Icc 0 1)) (h0 : v 0 = 0) (h1 : v 1 = 0)
      (hvb : ∀ x ∈ Icc 0 1, |v x| ≤ |u a|) (hD : ∀ x ∈ Ioo 0 1, HasDerivAt v (w x) x)
      (hD' : ∀ x ∈ Ioo 0 1, HasDerivAt w ((V x-E)*v x) x) :
      ∀ r ∈ Icc (0:ℝ) 1, 0 ≤ C*(r*(1-r))+v r := by
    apply scalar_barrier_principle _ (fun x => C*(1-2*x)+w x) (by fun_prop) (by simp [h0]) (by simp [h1])
    · intro x hx
      convert ((((hasDerivAt_id x).mul ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x))).const_mul C).add (hD x hx)) using 1
      dsimp
      ring
    · intro x hx hf
      have hb : 0 ≤ C*(x*(1-x)) := mul_nonneg hC.le (mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le))
      have hneg : v x ≤ 0 := by linarith
      have hV : 0 ≤ V x := pos x hx
      have hE := neg_abs_le (E*v x)
      have hab := mul_le_mul_of_nonneg_left (hvb x ⟨hx.1.le,hx.2.le⟩) (abs_nonneg E)
      rw [abs_mul] at hE
      refine ⟨-2*C+(V x-E)*v x,?_,?_⟩
      · dsimp [C] at *
        nlinarith only [hE,hab,mul_nonpos_of_nonneg_of_nonpos hV hneg,mul_nonneg (abs_nonneg E) (abs_nonneg (u a))]
      · convert ((((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).const_mul 2)).const_mul C).add (hD' x hx)) using 1
        dsimp
        ring
  refine ⟨C,hC,fun r hr => abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [H u g hU hz h₁ (fun _ hx => hm hx) hu hg r hr]
  · have hn := H (fun x => -u x) (fun x => -g x) hU.neg (by simp [hz]) (by simp [h₁])
        (fun _ hx => by simpa only [abs_neg] using hm hx) (fun x hx => (hu x hx).neg)
        (fun x hx => by simpa only [mul_neg] using (hg x hx).neg) r hr
    linarith only [hn]


private theorem endpoint_bounds {d q E : ℝ} (hd : 1<d) (hq : 1≤q) (ψ η : ℝ→ℝ)
    (hC : Continuous ψ) (h1 : ψ 1=0)
    (dψ : ∀ r∈Ioo (0:ℝ) 1, HasDerivAt ψ ((powerProfile d r)⁻¹*η r) r)
    (dη : ∀ r∈Ioo (0:ℝ) 1, HasDerivAt η ((q^2*(powerProfile d r)⁻¹-E*powerProfile d r)*ψ r) r) :
    ∃ M : ℝ, 0≤M ∧ ∀ r∈Ioo (0:ℝ) 1,
      |sqrt (powerProfile d r)*ψ r|≤M*r ∧ |sqrt (powerProfile d r)*ψ r|≤M*(1-r) := by
  have hhalf : 0<d/2 := by linarith
  have cont : Continuous (unitaryMode d ψ) := (continuous_rpow_const hhalf.le).mul hC
  have zero : unitaryMode d ψ 0=0 := by simp [unitaryMode,zero_rpow hhalf.ne']
  have one : unitaryMode d ψ 1=0 := by simp [unitaryMode,h1]
  obtain ⟨M,hM,cap⟩ := dirichlet_tent (fun _ hr => power_potential_nonneg hd hq hr) cont.continuousOn zero one
    (fun r hr => (unitary_equation d q E ψ η dψ dη r hr).1)
    (fun r hr => (unitary_equation d q E ψ η dψ dη r hr).2)
  refine ⟨M,hM.le,fun r hr => ?_⟩
  have root : sqrt (powerProfile d r) = r^(d/2) := by
    rw [powerProfile,Real.sqrt_eq_rpow,←rpow_mul hr.1.le,div_eq_mul_inv]
    congr 1
    ring
  rw [root]
  have h := cap r ⟨hr.1.le,hr.2.le⟩
  exact ⟨h.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr.1.le (by linarith [hr.1])) hM.le),
    h.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by linarith [hr.2]) hr.2.le) hM.le)⟩

/-- Spectral graph closure of the angular test form, including d near one. -/
theorem power_friedrichs {ι : Type*} {d q : ℝ} (hd : 1<d) (hq : 1≤q)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι→ℝ)
    (heig : ∀ i, weightedGreenOperator (powerProfile d) (profile_regular hd).1
      (profile_regular hd).2.2.1 (zero_lt_one.trans_le hq) zero_le_one (profile_regular hd).2.2.2 (b i)=e i • b i) :
    (UV.PositiveInverseForm.testPairs b e (weightedTestEmbedding (powerProfile d) (profile_regular hd).1)).topologicalClosure =
      UV.PositiveInverseForm.formGraph b e := by
  let f := powerProfile d
  let hf := (profile_regular hd).1
  let hpos := (profile_regular hd).2.2.1
  have hc := zero_lt_one.trans_le hq
  have bd := (profile_regular hd).2.2.2
  have tip := power_clock_tip hd
  have he i := weightedGreen_eigenvalue_pos f hf (profile_regular hd).2.1 hpos hc zero_le_one bd tip (b.orthonormal.ne_zero i) (heig i)
  apply UV.PositiveInverseForm.form_core_of_energy_approximation b e he
    (weightedTestEmbedding f hf) (fun ψ => weightedEnergy f q ψ)
    (weighted_test_form_lift f hf (profile_regular hd).2.1 hpos hc zero_le_one bd tip b e heig)
  intro i
  let u := b i
  obtain ⟨ψ,η,_,hC,_,h1,hRep,hDψ,hDη,_,hInt,hEnergy⟩ :=
    weightedGreen_eigenmode_energy_data f hf hpos hc zero_le_one bd tip (he i).ne' u (heig i)
  obtain ⟨M,hM,hEndpoint⟩ := endpoint_bounds hd hq ψ η hC h1 hDψ hDη
  have hψC1 := flux_state_C1_interior f ψ η hf (fun r hr => hpos r hr.1) hDψ
    (fun r hr => (hDη r hr).continuousAt.continuousWithinAt)
  have hU : weightedStateVector f hf ψ hC = u := by
    apply Lp.ext
    filter_upwards [weightedStateVector_coe f hf ψ hC, hRep] with r hs hu
    exact hs.trans hu.symm
  have hE := weighted_cutoff_energy_tendsto f ψ hf (fun r hr => hpos r hr.1) hC
    (fun r hr => (hDψ r hr).differentiableAt) q hInt hM
    (fun r hr => (hEndpoint r hr).1) (fun r hr => (hEndpoint r hr).2)
  have hL := weighted_cutoff_state_tendsto f hf ψ hC
  rw [hEnergy] at hE
  rw [hU] at hL
  have target : (u,(e i)⁻¹ * ‖u‖^2) ∈ closure (weightedEnergyPairs f hf q) := by
    apply isClosed_closure.mem_of_tendsto (b := (atTop : Filter ℝ)) (hL.prodMk_nhds hE)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact compact_C1_energy_pair_in_closure f hf hpos q _
      (cutoff_C1 hψC1 (radialCutoff_smooth t) (radialCutoff_tsupport ht))
      (tsupport_mul_subset_left.trans (radialCutoff_tsupport ht))

  simpa only [u,b.orthonormal.norm_eq_one i,one_pow,mul_one,weightedEnergyPairs] using target

end UV.HeatLinkGround
