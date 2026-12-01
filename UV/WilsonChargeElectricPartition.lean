import UV.WilsonChargeConnectedSource
import UV.WilsonPhotonVacuumSmooth

/-! Exponentiating the real-charge connected orders of the physical Wilson
weight. Each finite order is a finite sum of products of connected loops. -/
noncomputable section
namespace UV.WilsonCharge
open Filter Finset MeasureTheory UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
open scoped Topology

private theorem exp_zero_jet (n : ℕ) (v : Fin n→ℂ) :
    iteratedFDeriv ℝ n Complex.exp 0 v=∏ i,v i := by
  have h := NormedSpace.exp_hasFPowerSeriesOnBall (𝕂:=ℝ) (𝔸:=ℂ)
  rw [Complex.exp_eq_exp_ℂ,←NormedSpace.exp_ℝ_ℂ_eq_exp_ℂ_ℂ,h.iteratedFDeriv_eq_sum_of_completeSpace]
  have perm (σ : Equiv.Perm (Fin n)) : (∏ i,v (σ i))=∏ i,v i := Equiv.prod_comp σ v
  simp only [NormedSpace.expSeries,ContinuousMultilinearMap.smul_apply,ContinuousMultilinearMap.mkPiAlgebraFin_apply,
    List.prod_ofFn,perm,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
  simp [Complex.real_smul, nsmul_eq_mul, Nat.factorial_ne_zero]

private theorem exp_log_jet (u : ℝ→ℂ) (smooth : ContDiff ℝ (⊤:ℕ∞) u) (u0 : u 0=1) (p : ℕ) :
    iteratedDeriv p u 0=∑ c : OrderedFinpartition p,∏ i,iteratedDeriv (c.partSize i) (Complex.log ∘ u) 0 := by
  have sl : u 0∈Complex.slitPlane := by simp [u0]
  have d : ContDiffAt ℝ p (Complex.log ∘ u) 0 :=
    ((Complex.contDiffAt_log sl).restrict_scalars ℝ).comp 0 ((contDiff_infty.mp smooth p).contDiffAt)
  have eq : u =ᶠ[𝓝 0] Complex.exp ∘ (Complex.log ∘ u) := by
    filter_upwards [smooth.continuous.continuousAt.eventually_ne (show u 0≠0 by simp [u0])] with e he
    exact (Complex.exp_log he).symm
  rw [eq.iteratedDeriv_eq p,iteratedDeriv_vcomp_eq_sum_orderedFinpartition
    ((Complex.contDiff_exp (𝕜:=ℝ) (n:=(p:WithTop ℕ∞))).contDiffAt) d le_rfl]
  simp only [Function.comp_apply,u0,Complex.log_one,exp_zero_jet]

variable {m w : ℝ} (hm : 0<m) (hw : 0≤w) (h : Fin 4→ℝ) (hh : ∀ j,1≤h j)
    {X : Fin 4→Bool→Torus→ℝ} (mx : ∀ j b,Measurable (X j b))
    (mom : ∀ j b (k : ℕ),MemLp (fun x => |X j b x|^k) 2 normalizedTorusVolume)

/-- At every real electric derivative order at zero, the full fixed-sample
weight carries the original zero-photon weight and all finite partitions
into connected charged loops. -/
theorem physical_electric_weight_orders
    (rev : ∀ j x,X j false x= -X j true (x-wilsonAxisDisplacement j (h j))) (p : ℕ) :
    iteratedDeriv p (chargeWeight m w 1 h mx mom) 0 =
      (wilsonZeroPhotonWeight m w h:ℂ) * ∑ c : OrderedFinpartition p,
        ∏ j,connectedElectricJet hm hw h hh mx mom (c.partSize j) := by
  let W := chargeWeight m w 1 h mx mom
  let f : ℂ := wilsonZeroPhotonWeight m w h
  let u := fun e => W e/f
  have sw := (all_sample_charge_orders m w 1 h mx mom).1
  have su : ContDiff ℝ (⊤:ℕ∞) u := sw.mul contDiff_const
  have nz : f≠0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have eq : W = wilsonZeroPhotonWeight m w h • u := funext fun e => by change W e = f * (W e/f); field_simp
  change iteratedDeriv p W 0 = _
  rw [eq,iteratedDeriv_const_smul ((contDiff_infty.mp su p).contDiffAt) (wilsonZeroPhotonWeight m w h),exp_log_jet u su
    (physical_zero_charge_ratio hm hw h hh mx mom rev)]
  simp only [Complex.real_smul]
  exact congrArg (f * ·) (sum_congr rfl fun c _ => prod_congr rfl fun j _ =>
    physical_connected_electric_orders hm hw h hh mx mom rev _)
end UV.WilsonCharge
