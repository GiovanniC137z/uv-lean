import UV.NeutralFinishFK

/-! Unequal final times on a common heat mesh. -/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Topology
open private split_bound heat_norm heat_smooth from UV.NeutralFinishProduct
open private core_closure from UV.NeutralFinishLimit
open private UV.SeamResummed.heat_diff from UV.NeutralTipSlabVariation
private abbrev Op := RadialL2→L[ℂ]RadialL2
private abbrev G := complexNeutralGreen
private abbrev P := neutralFriedrichsHeat
private abbrev u := neutralPreparedMode
private local instance : Nontrivial RadialL2 := ⟨⟨neutralPreparedMode,0,fun h => by
  have h1 := neutral_prepared_mode_unit
  rw [h,norm_zero] at h1
  norm_num at h1⟩⟩

private theorem continuous_heat (R : Op) {t : ℝ} (ht : 0<t) :
    ContinuousAt (fun s => cfc (inverseHeat s) R) t := by
  let K := Icc (t/2) (t+1)
  have c : ContinuousOn (Function.uncurry inverseHeat) (K ×ˢ spectrum ℝ R) := by
    apply (expNegInvGlue.contDiff (n:=1)).continuous.comp_continuousOn
    exact continuous_snd.continuousOn.div continuous_fst.continuousOn
      (fun x hx => ((half_pos ht).trans_le hx.1.1).ne')
  have mem : K ∈ 𝓝 t := Icc_mem_nhds (half_lt_self ht) (lt_add_one _)
  have u := ((isCompact_Icc.prod (spectrum.isCompact (𝕜:=ℝ) R)).uniformContinuousOn_of_continuous c).tendstoUniformlyOn
    (F:=inverseHeat) (mem_of_mem_nhds mem)
  rw [nhdsWithin_eq_nhds.mpr mem] at u
  exact continuousAt_cfc_fun u (Eventually.of_forall fun x => (UV.SeamResummed.heat_diff x).continuous.continuousOn)

private theorem mesh_core {R M : Op} {t : ℝ} (ht : 0<t) (hr : 0 ≤ R) (rel : G*(1-M*R)=R)
    (h : ℕ→ℝ) (k : ℕ→ℕ) (hp : ∀ n,0<h n) (hz : Tendsto h atTop (𝓝 0))
    (dur : Tendsto (fun n => (k n:ℝ)*h n) atTop (𝓝 t))
    (hc : ∀ᶠ n : ℕ in atTop, ‖(1-(h n) • M)*P (h n)‖≤1) :
    Tendsto (fun n : ℕ => ((1-(h n) • M)*P (h n))^(k n)*(R*R)) atTop
      (𝓝 ((R*R)*cfc (inverseHeat t) R)) := by
  let K := ‖1-M*R‖
  let f := fun n => ((1-(h n) • M)*P (h n))^(k n)*(R*R)
  let g := fun n => (R*R)*cfc (inverseHeat (k n*h n)) R
  have gl : Tendsto g atTop (𝓝 ((R*R)*cfc (inverseHeat t) R)) :=
    ((continuous_heat R ht).tendsto.comp dur).const_mul _
  have dl : Tendsto (fun n => f n-g n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    let C := K+1/2+‖M‖*(K+K)*‖R‖
    have z : Tendsto (fun n => h n*(2*K*‖R‖+(k n*h n)*C)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hz.mul ((dur.mul_const C).const_add (2*K*‖R‖))
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ z
    filter_upwards [hc,dur.eventually_const_lt ht] with n hcn hn
    have kn : 0<k n := Nat.pos_of_ne_zero (fun eq => by simp [eq] at hn)
    refine (split_bound (hp n) hr rel hcn kn).trans (le_of_eq ?_)
    dsimp [C,K]
    ring
  simpa only [sub_add_cancel,zero_add] using dl.add gl

private theorem mesh_vacuum {R M : RadialL2→L[ℂ]RadialL2} {t : ℝ} (ht : 0<t)
    (hr : 0 ≤ R) (rel : complexNeutralGreen*(1-M*R)=R)
    (h : ℕ→ℝ) (k : ℕ→ℕ) (hpos : ∀ n,0<h n) (hz : Tendsto h atTop (𝓝 0))
    (dur : Tendsto (fun n => (k n:ℝ)*h n) atTop (𝓝 t))
    (hc : ∀ᶠ n : ℕ in atTop, ‖(1-(h n) • M)*neutralFriedrichsHeat (h n)‖≤1) :
    Tendsto (fun n : ℕ => (neutralFriedrichsHeat (h n)*((1-(h n) • M)*neutralFriedrichsHeat (h n))^(k n)) neutralPreparedMode) atTop
      (𝓝 (cfc (inverseHeat t) R neutralPreparedMode)) := by
  let Q : Op := cfc (inverseHeat t) R
  let S := fun n : ℕ => ((1-(h n) • M)*neutralFriedrichsHeat (h n))^(k n)
  let A := fun n : ℕ => P (h n)*S n
  have lim' := mesh_core ht hr rel h k hpos hz dur hc
  have pg := (ContinuousLinearMap.nonneg_iff_isPositive _).mpr complex_neutral_green_isPositive
  have hp : ∀ᶠ n : ℕ in atTop, ‖P (h n)‖≤1 :=
    Eventually.of_forall fun n => heat_norm (hpos n) pg
  have lim : Tendsto (fun n => A n*(R*R)) atTop (𝓝 ((R*R)*Q)) := by
    have hs : Tendsto (fun n : ℕ => (1-P (h n))*G) atTop (𝓝 (0:Op)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simp only [sub_zero]
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hz
      filter_upwards with n
      have c := cfc_commute_cfc (fun x : ℝ => x) (inverseHeat (h n)) G
      rw [cfc_id' ℝ G complex_neutral_green_isPositive.isSelfAdjoint] at c
      erw [←((Commute.one_right G).sub_right c).eq]
      exact (heat_smooth (hpos n) pg).1
    have near : Tendsto (fun n : ℕ => P (h n)*(S n*(R*R)-(R*R)*Q)) atTop (𝓝 (0:Op)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simp only [sub_zero]
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (tendsto_iff_norm_sub_tendsto_zero.mp lim')
      filter_upwards [hp] with n h
      exact (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) h)
    have l := (near.sub (((hs.mul_const (1-M*R)).mul_const R).mul_const Q)).add_const ((R*R)*Q)
    simp only [zero_mul,sub_zero,zero_add] at l
    apply l.congr
    intro n
    change _=P (h n)*S n*(R*R)
    rw [mul_assoc _ G,rel]
    noncomm_ring
  have com : Commute R Q := by
    have h := cfc_commute_cfc (fun x : ℝ => x) (inverseHeat t) R
    rwa [cfc_id' ℝ R (IsSelfAdjoint.of_nonneg hr)] at h
  rw [(com.mul_left com).eq] at lim
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨_,⟨v,rfl⟩,hv⟩ := Metric.mem_closure_iff.mp (core_closure hr rel) (ε/3) (by positivity)
  let w := (R*R) v
  have lv : Tendsto (fun n => A n w) atTop (𝓝 (Q w)) :=
    (ContinuousLinearMap.apply ℂ RadialL2 v).continuous.continuousAt.tendsto.comp lim
  have ctr (L : Op) (hl : ‖L‖≤1) : dist (L u) (L w) < ε/3 := by
    rw [dist_eq_norm,←map_sub]
    exact ((L.le_of_opNorm_le hl _).trans (one_mul _).le).trans_lt (dist_eq_norm u w ▸ hv)
  filter_upwards [hc,hp,Metric.tendsto_nhds.mp lv (ε/3) (by positivity)] with n hc' hp' hn
  change dist (A n u) (Q u)<_
  exact (dist_triangle4_right _ _ (A n w) (Q w)).trans_lt (by
    linarith [ctr Q (heat_norm ht hr),ctr (A n) ((norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hp').trans
      ((norm_pow_le ..).trans (pow_le_one₀ (norm_nonneg _) hc'))))])


end UV.OpticalPairVolume
