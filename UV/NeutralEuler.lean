import UV.NeutralClassical

/-! Pass the comparison to the actual spectral heat by strong convergence. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.NeutralGaussian

open UV.CollarEigenmode UV.ExpandedNormalWord UV.ExpandedRadialOperator
open UV.ExpandedSpectralHeat UV.ExpandedBoundedRadialKernel
open UV.ExpandedNeutralRadial UV.ExpandedPositiveHeatGreen UV.ChargedSurvival
open UV.ContinueCollarHSIdentity (radialMeasure)
local notation "μ" => radialMeasure
local notation "I" => Icc (0:ℝ) 1
local notation "J" => Ioc (0:ℝ) 1

variable {ι : Type*} (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, neutralGreenOperator (b i) = e i • b i)
variable {T : ℝ} {f g w : ℝ → ℝ → ℝ}

theorem iterate_strip (m : Strip T f g w) {ε δ t : ℝ} (hε : 0<ε)
    (H : UniformStep T f w ε δ) (ht : 0<t) (hδ : t<δ)
    {v : ℝ → ℝ} (hv : Continuous v) (h₀ : ∀ x∈I,v x ≤ f 0 x)
    (n : ℕ) (hn : (n:ℝ)*t≤T) :
    ∃ u : ℝ → ℝ, ∃ hu : Continuous u,
      (neutralRealResolvent b e he t)^[n] (regularRadial v hv) = regularRadial u hu ∧
        ∀ x∈I, u x ≤ f ((n:ℝ)*t) x+(n:ℝ)*t*ε := by
  induction n with
  | zero => exact ⟨v,hv,rfl,by simpa using h₀⟩
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hn ⊢
    obtain ⟨r,hr,hR,hv'⟩ := ih (by linarith)
    obtain ⟨u,d,s,h⟩ := neutral_step b e he ht r hr
    refine ⟨u,s.cont,?_,m.compare hε H s (by positivity) ht hn hδ hv'⟩
    rw [Function.iterate_succ_apply',hR,h]

theorem compare_strip (m : Strip T f g w) (ht : 0<T)
    {v : ℝ → ℝ} (hv : Continuous v) (h₀ : ∀ x∈I,v x ≤ f 0 x)
    {r : ℝ} (hr : r∈J) :
    (∫ x,(flowData b e he).heatKernel T r x*v x ∂μ) ≤ f T r := by
  apply le_of_forall_pos_le_add
  intro a ha
  let ε := a/T
  have hε : 0<ε := div_pos ha ht
  obtain ⟨δ,hδ,H⟩ := m.uniform hε
  let F := regularRadial v hv
  let W := fun x => f T x+a
  have hw : Continuous W := (m.cont T ⟨ht.le,le_rfl⟩).add continuous_const
  let G := regularRadial W hw
  let U := fun n : ℕ => (neutralRealResolvent b e he (T/n))^[n] F
  let d := flowData b e he
  have hG : ∀ᵐ x ∂μ,G x=W x := regularRadial_coe W hw
  have h : nonnegativeRadial (G - d.heat T F) := by
    apply nonnegativeRadial_isClosed.mem_of_tendsto
      (tendsto_const_nhds.sub (euler b e he ht F))
    filter_upwards [eventually_gt_atTop 0,
      (tendsto_const_div_atTop_nhds_zero_nat T).eventually_lt_const hδ] with n hn hδ'
    have hn' : 0<(n:ℝ) := by exact_mod_cast hn
    have hnT : (n:ℝ)*(T/n)=T := mul_div_cancel₀ _ hn'.ne'
    obtain ⟨u,hu,hE,hU⟩ := iterate_strip b e he m hε H (div_pos ht hn') hδ' hv h₀ n hnT.le
    have hU' : ∀ᵐ x ∂μ,U n x=u x := by unfold U F;rw [hE];exact regularRadial_coe u hu
    change nonnegativeRadial (G-U n)
    filter_upwards [hG,hU',Lp.coeFn_sub G (U n),ae_restrict_mem (s:=J) measurableSet_Ioc]
      with x hg hux hs hx
    rw [hs,Pi.sub_apply,hg,hux]
    exact sub_nonneg.mpr (by simpa only [hnT,ε,mul_div_cancel₀ _ ht.ne',W] using hU x (Ioc_subset_Icc_self hx))
  have hi : ∀ᵐ x ∂μ, ⟪heatColumn d ht x,F⟫ ≤ W x := by
    filter_upwards [hG,h,Lp.coeFn_sub G (d.heat T F),d.heatKernel_realization ht F]
      with x hg he' hs hx
    rw [hs,Pi.sub_apply,hg,hx] at he'
    rw [realization]
    exact sub_nonneg.mp he'
  have hc : Continuous (fun x => ⟪heatColumn d ht x,F⟫) :=
    (heatColumn_continuous _ ht).inner continuous_const
  have hle : ⟪heatColumn d ht r,F⟫ ≤ W r :=
    min_eq_left_iff.mp (Measure.eqOn_Ioc_of_ae_eq volume (hi.mono fun _ hx => min_eq_left hx)
      (hc.inf hw).continuousOn hc.continuousOn hr)
  rw [realization] at hle
  exact le_of_eq_of_le (integral_congr_ae ((regularRadial_coe v hv).mono fun x hx =>
    congrArg (d.heatKernel T r x * ·) hx.symm)) hle

end UV.NeutralGaussian
