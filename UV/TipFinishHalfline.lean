import UV.TipFinishWindows

/-!
Glue the conditional unit slabs into one continuous path and use that
path for both the initial chord and the evolving Coulomb term.  All
windows and the exponential duration are realized simultaneously.
-/
noncomputable section
namespace UV.SeamResummed
open MeasureTheory ProbabilityTheory Set Filter UV.OpticalPairVolume UV.NeutralTipCharge
open scoped ENNReal Topology Classical

namespace WindowChain

private def clock (j : ℕ) : C(ℝ,ℝ) :=
  ⟨fun t => min 1 (max 0 (t - (j:ℝ))), by fun_prop⟩

/-- First n slab increments, frozen at the endpoints of each slab.
On matched data the sum telescopes at every integer boundary. -/
private def prefixPath : ℕ → NeutralWindows → C(ℝ,ℝ)
  | 0, x => ContinuousMap.const _ ((x 0).val 0)
  | n+1, x => prefixPath n x + (x n).val.comp (clock n) - ContinuousMap.const _ ((x n).val 0)

private theorem observe (j : ℕ) : Measurable (fun x : NeutralWindows => (x j).val) :=
  (show Continuous (fun q : RadialHistory 1 => q.val) from continuous_subtype_val).measurable.comp
    (measurable_pi_apply _)

private theorem mconst (j : ℕ) :
    Measurable (fun x : NeutralWindows => ContinuousMap.const ℝ ((x j).val 0)) := by
  have c : Continuous (ContinuousMap.const ℝ : ℝ → C(ℝ,ℝ)) :=
    ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst
  exact c.measurable.comp ((continuous_eval_const _).measurable.comp (observe j))

private theorem measurable_prefix (n : ℕ) : Measurable (prefixPath n) := by
  induction n with
  | zero => exact mconst 0
  | succ n ih =>
    exact (ih.add ((ContinuousMap.continuous_precomp (Z:=ℝ) (clock n)).measurable.comp (observe n))).sub
      (mconst n)

private theorem frozen {t : ℝ} (x : NeutralWindows) {n : ℕ} (ht : t ≤ n) :
    prefixPath (n+1) x t = prefixPath n x t := by
  simp [prefixPath,clock,max_eq_left (sub_nonpos.mpr ht)]

private theorem stable {t : ℝ} (x : NeutralWindows) {n : ℕ} (ht : t ≤ n) :
    prefixPath n x t = prefixPath ⌈t⌉₊ x t := by
  have h := Nat.ceil_le.mpr ht
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ j hj ih => exact (frozen x (Nat.ceil_le.mp hj)).trans (ih (Nat.ceil_le.mp hj))

private def glue (x : NeutralWindows) : C(ℝ,ℝ) :=
  ⟨fun t => prefixPath ⌈t⌉₊ x t, by
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨n,hn⟩ := exists_nat_gt t
    apply (prefixPath n x).continuous.continuousAt.congr
    filter_upwards [gt_mem_nhds hn] with s hs
    exact stable x (le_of_lt hs)⟩

private theorem measurable_glue : Measurable glue := by
  apply measurable_of_tendsto_metrizable measurable_prefix
  apply tendsto_pi_nhds.mpr
  intro x
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  obtain ⟨b,hb⟩ := hK.bddAbove
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop ⌈b⌉₊] with n hn
  intro t ht
  have eq : prefixPath n x t = glue x t := stable x (le_trans (hb ht) (Nat.ceil_le.mp hn))
  rwa [eq,dist_self]

private def matched (x : NeutralWindows) : Prop :=
  ∀ n, (x n).val 1 = (x (n+1)).val 0

private theorem prefix_at_end {x : NeutralWindows} (hx : matched x)
    (n : ℕ) {t : ℝ} (ht : (n:ℝ) ≤ t) : prefixPath n x t = (x n).val 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    push_cast at ht
    have h1 : 1 ≤ t-(n:ℝ) := by linarith
    simp only [prefixPath,ContinuousMap.sub_apply,ContinuousMap.add_apply,ContinuousMap.comp_apply,
      ContinuousMap.const_apply,ih (by linarith),clock,ContinuousMap.coe_mk,
      min_eq_left (le_trans h1 (le_max_right _ _))]
    rw [add_sub_cancel_left,hx n]

private theorem glue_eq {x : NeutralWindows} (hx : matched x)
    (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    glue x (n+t) = (x n).val t := by
  have hn : (n:ℝ)+t ≤ ((n+1:ℕ):ℝ) := by push_cast; exact add_le_add_left ht.2 _
  change prefixPath _ _ _ = _
  rw [← stable x hn]
  simp only [prefixPath,ContinuousMap.sub_apply,ContinuousMap.add_apply,ContinuousMap.comp_apply,
    ContinuousMap.const_apply,prefix_at_end hx n (le_add_of_nonneg_right ht.1),clock,
    ContinuousMap.coe_mk,add_sub_cancel_left,max_eq_right ht.1,min_eq_right ht.2]

/-- The radius on the half-line, extended constantly to negative times.
The fallback path is used only off the full-measure matching event. -/
def neutralHalflineRadius (x : NeutralWindows) : C(ℝ,ℝ) :=
  if matched x then glue x else ContinuousMap.const _ 1

theorem neutral_halfline_measurable : Measurable neutralHalflineRadius := by
  refine Measurable.ite ?_ measurable_glue measurable_const
  simp only [matched,setOf_forall]
  exact MeasurableSet.iInter fun n => measurableSet_eq_fun
    ((continuous_eval_const _).measurable.comp (observe n))
    ((continuous_eval_const _).measurable.comp (observe (n+1)))

private theorem split_time {t : ℝ} (ht : 0 ≤ t) : ∃ n : ℕ, ∃ u ∈ Icc (0:ℝ) 1, t = n + u :=
  ⟨⌊t⌋₊, t-⌊t⌋₊,⟨sub_nonneg.mpr (Nat.floor_le ht),by linarith [Nat.lt_floor_add_one t]⟩,by ring⟩

theorem neutral_halfline_positive (x : NeutralWindows) (t : ℝ) (ht : 0 ≤ t) :
    0 < neutralHalflineRadius x t := by
  obtain ⟨j,u,hu,rfl⟩ := split_time ht
  unfold neutralHalflineRadius
  split
  · rename_i h
    rw [glue_eq h j u hu]
    exact (x j).property u hu
  · exact zero_lt_one

theorem neutral_halfline_windows : ∀ᵐ x ∂neutralWindowLaw, ∀ j : ℕ, ∀ t ∈ Icc (0:ℝ) 1,
    neutralHalflineRadius x (j+t) = (x j).val t := by
  filter_upwards [neutral_window_matches] with x hx
  intro j t ht
  rw [neutralHalflineRadius,if_pos (show matched x from hx),glue_eq hx j t ht]

theorem neutral_halfline_marginal (t : ℝ) (ht : 0 ≤ t) :
    neutralWindowLaw.map (fun x => neutralHalflineRadius x t) = quarticRadiusLaw neutralChargeDensity := by
  obtain ⟨j,u,hu,rfl⟩ := split_time ht
  have m : Measurable (fun q : RadialHistory 1 => q.val u) :=
    ((continuous_eval_const _).comp continuous_subtype_val).measurable
  rw [←neutral_continuous_radial_marginal zero_lt_one u,←neutral_window_marginal j,
    Measure.map_map m (measurable_pi_apply j)]
  exact Measure.map_congr (neutral_halfline_windows.mono fun _ h => h j u hu)

end WindowChain
open WindowChain

def markedHalflineLaw (κ : ℝ) : Measure (NeutralWindows × HeatStepSpace) :=
  neutralWindowLaw.prod (heatStepLaw κ)

def markedRadius (x : NeutralWindows × HeatStepSpace) := neutralHalflineRadius x.1

theorem neutral_halfline_stationary {κ : ℝ} (hk : 0 < κ) :
    LocalStationaryWindows (markedHalflineLaw κ) (neutralReferenceLaw zero_lt_one) markedRadius := by
  letI := heat_step_probability hk
  intro j
  refine ⟨(fun x => x.1 j),(measurable_pi_apply _).comp measurable_fst,?_,?_⟩
  · change (neutralWindowLaw.prod (heatStepLaw κ)).map ((fun x : NeutralWindows => x j) ∘ Prod.fst) = _
    rw [←Measure.map_map (measurable_pi_apply _) measurable_fst,Measure.map_fst_prod,measure_univ,
      one_smul,neutral_window_marginal,neutral_reference_retilt]
  · filter_upwards [(Measure.quasiMeasurePreserving_fst (ν:=heatStepLaw κ)).ae neutral_halfline_windows] with x hx
    exact fun t ht => (hx j t ht).symm

theorem neutral_halfline_marking {κ : ℝ} (hk : 0 < κ) :
    (markedHalflineLaw κ).map (fun x => (markedRadius x 0,x.2)) =
      (quarticRadiusLaw neutralChargeDensity).prod (heatStepLaw κ) := by
  letI := heat_step_probability hk
  letI := neutral_window_probability
  have me : Measurable (fun x => neutralHalflineRadius x 0) :=
    (continuous_eval_const _).measurable.comp neutral_halfline_measurable
  change (neutralWindowLaw.prod (heatStepLaw κ)).map (Prod.map (fun x => neutralHalflineRadius x 0) id) = _
  rw [←Measure.map_prod_map _ _ me measurable_id,Measure.map_id,neutral_halfline_marginal 0 le_rfl]

/-- Actual half-line path integral with independent heat mark and the
evolving Coulomb cost.  No stationary-window, marking, or moment hypothesis
is required.  The resolvent interpretation is a distinct operator claim. -/
theorem neutral_halfline_charge_expansion {m d κ : ℝ} (hm : 0 < m) (hd : 0 < d) (hk : 0 < κ) :
    StationaryChargeExpansion (markedHalflineLaw κ) m (stationaryOneHopCost d markedRadius Prod.snd)
      (chordConstant κ (neutralTipValue^2)) := by
  obtain ⟨prob,mρ,nn,⟨B,hB,bd⟩,tip⟩ := neutral_density_data
  letI := neutral_reference_probability zero_lt_one
  letI := heat_step_probability hk
  letI := neutral_window_probability
  haveI : IsProbabilityMeasure (markedHalflineLaw κ) := by unfold markedHalflineLaw; infer_instance
  exact stationary_physical_one_hop_obstruction _ hm hd hk mρ (fun b _ => nn b)
    hB (pow_pos actual_neutral_tip.1 _) bd tip (neutralReferenceLaw zero_lt_one)
    markedRadius (neutral_halfline_measurable.comp measurable_fst)
    (fun x => neutral_halfline_positive x.1) Prod.snd measurable_snd (neutral_halfline_marking hk)
    (neutral_halfline_stationary hk)

end UV.SeamResummed
