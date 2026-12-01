import UV.NeutralTipDyadicLaw
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Summable oscillation and small-radius probabilities for the actual
dyadic radial process. They use fourth displacement moments and the
quartic tip density of the same preparation. -/
noncomputable section
namespace UV.OpticalPairVolume
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology
open UV.NeutralTipCharge
open private UV.OpticalPairVolume.pair_interior from UV.NeutralTipHeatIncrement

private abbrev groundLaw := quarticRadiusLaw neutralChargeDensity

theorem neutral_dyadic_edge {T : ℝ} (hT : 0<T) (n : ℕ) {i : ℕ} (hi : i<2^n) :
    (neutralDyadicLaw hT).map (fun x => (x n (i+1),x n i))=neutralGroundPairLaw (T/2^n) := by
  rw [←neutral_grid_edge (div_pos hT (by positivity)) hi]
  change _ = (neutralDyadicGrid T n).map _
  have m : Measurable (fun p : NeutralGrid => (p (i+1),p i)) := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  rw [←neutral_dyadic_grid_law hT n,Measure.map_map m (measurable_pi_apply n)]
  rfl

theorem neutral_dyadic_radius {T : ℝ} (hT : 0<T) (n : ℕ) {i : ℕ} (hi : i≤2^n) :
    (neutralDyadicLaw hT).map (fun x => x n i)=quarticRadiusLaw neutralChargeDensity := by
  haveI := neutral_density_data.1
  haveI := neutral_ground_kernel_markov (div_pos hT (by positivity : 0<(2:ℝ)^n))
  have m (j : ℕ) : Measurable (fun x : ℕ → NeutralGrid => (x n (j+1),x n j)) :=
    ((measurable_pi_apply _).comp (measurable_pi_apply _)).prodMk
      ((measurable_pi_apply _).comp (measurable_pi_apply _))
  cases i with
  | zero =>
    have e := congrArg Measure.snd (neutral_dyadic_edge hT n (by positivity : 0<2^n))
    rw [neutralGroundPairLaw,Measure.snd_compProd] at e
    rw [←neutral_ground_kernel_stationary (div_pos hT (by positivity : 0<(2:ℝ)^n))]
    simpa only [Measure.snd,Measure.map_map measurable_snd (m 0)] using e
  | succ j =>
    have e := congrArg Measure.fst (neutral_dyadic_edge hT n (i:=j) (by omega))
    rw [neutralGroundPairLaw,Measure.fst_compProd] at e
    simpa only [Measure.fst,Measure.map_map measurable_fst (m j)] using e

/-- Small-ball upper bound for the actual stationary radius, including the
normalization of the prepared state. -/
theorem neutral_radius_small_mass :
    ∃ B : ℝ, 0≤B ∧ ∀ δ : ℝ, 0<δ → (quarticRadiusLaw neutralChargeDensity).real (Iic δ) ≤ B*δ^5 := by
  obtain ⟨B,hB,cap⟩ := neutral_density_data.2.2.2.1
  refine ⟨B,hB,?_⟩
  intro δ hδ
  have e : Iic δ ∩ Ioi (0:ℝ)=Ioc 0 δ := inter_comm .. |>.trans (by rfl)
  have b : groundLaw (Iic δ) ≤ ENNReal.ofReal (B*δ^5) := by
    unfold groundLaw quarticRadiusLaw
    rw [withDensity_apply _ measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,e]
    calc
      _ ≤ ∫⁻ _ in Ioc (0:ℝ) δ, ENNReal.ofReal (B*δ^4) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=δ))] with r hr
        apply ENNReal.ofReal_le_ofReal
        rw [mul_comm]
        exact mul_le_mul ((le_abs_self _).trans (cap r hr.1)) (pow_le_pow_left₀ hr.1.le hr.2 _) (by positivity) hB
      _ = _ := by
        rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
          ←ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top b).trans_eq (ENNReal.toReal_ofReal (by positivity))

private theorem edge_tail {T : ℝ} (hT : 0<T) :
    ∃ C : ℝ, 0≤C ∧ ∀ (n i : ℕ), i<2^n → ∀ δ : ℝ, 0<δ →
      (neutralDyadicLaw hT).real {x | δ≤|x n i-x n (i+1)|} ≤ C*(T/2^n)^2/δ^4 := by
  obtain ⟨C,hC,bound⟩ := neutral_ground_fourth_increment T
  refine ⟨C,hC,?_⟩
  intro n i hi δ hδ
  let t := T/2^n
  have ht : 0<t := div_pos hT (by positivity)
  have tT : t≤T := div_le_self hT.le (one_le_pow₀ (by norm_num))
  let μ := neutralGroundPairLaw t
  haveI : IsProbabilityMeasure μ := neutral_ground_pair_probability ht
  have hI : Integrable (fun x : ℝ×ℝ => (x.2-x.1)^4) μ := by
    apply Integrable.of_bound (C:=1) (by fun_prop)
    filter_upwards [UV.OpticalPairVolume.pair_interior t] with x hx
    rw [norm_pow]
    apply pow_le_one₀ (norm_nonneg _)
    exact abs_le.mpr ⟨by linarith [hx.1.2,hx.2.1],by linarith [hx.1.1,hx.2.2]⟩
  let A := {x : ℝ×ℝ | δ≤|x.2-x.1|}
  have mA : MeasurableSet A := measurableSet_le measurable_const (measurable_snd.sub measurable_fst).abs
  let f := fun x : ℕ → NeutralGrid => (x n (i+1),x n i)
  have mf : Measurable f := ((measurable_pi_apply _).comp (measurable_pi_apply _)).prodMk
    ((measurable_pi_apply _).comp (measurable_pi_apply _))
  have eqn : (neutralDyadicLaw hT).real (f ⁻¹' A)=μ.real A := by
    rw [←map_measureReal_apply mf mA,neutral_dyadic_edge hT n hi]
  rw [show {x : ℕ → NeutralGrid | δ≤|x n i-x n (i+1)|}=f ⁻¹' A from rfl,eqn]
  apply (le_div_iff₀ (pow_pos hδ 4)).mpr
  have b := mul_meas_ge_le_integral_of_nonneg (μ:=μ) (.of_forall fun x => by positivity) hI (δ^4)
  have inc : A ⊆ {x : ℝ×ℝ | δ^4≤(x.2-x.1)^4} := fun x hx => by
    simpa only [Even.pow_abs (by decide : Even 4)] using pow_le_pow_left₀ hδ.le hx 4
  exact (mul_comm ..).le.trans ((mul_le_mul_of_nonneg_left (measureReal_mono inc) (pow_nonneg hδ.le _)).trans
    (b.trans (bound t ht tT)))

/-- The common oscillation scale is chosen so that both the fourth-moment
tail and the fifth-power tip tail are summable over all edges. -/
def neutralMeshRatio : ℝ := 6/7

private theorem eventually_small_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (S : ℕ → Set Ω) {C q : ℝ} (hC : 0≤C) (hq : 0≤q) (hq' : q<1)
    (bound : ∀ n, μ.real (S n) ≤ C*q^n) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x∉S n := by
  apply ae_eventually_notMem
  apply ne_top_of_le_ne_top (b:=ENNReal.ofReal (∑' n : ℕ, C*q^n)) ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hC (pow_nonneg hq n))
    ((summable_geometric_of_lt_one hq hq').mul_left C)]
  exact ENNReal.tsum_le_tsum fun n => (ofReal_measureReal (μ:=μ) (s:=S n)).symm.trans_le (ENNReal.ofReal_le_ofReal (bound n))

/-- On one full-measure set all sufficiently fine edges have small oscillation
and every sample stays farther from zero than a fixed multiple of that scale. -/
theorem neutral_dyadic_oscillation_and_tip {T : ℝ} (hT : 0<T) (L : ℝ) (hL : 0<L) :
    ∀ᵐ x ∂neutralDyadicLaw hT, ∀ᶠ n in atTop,
      (∀ i : ℕ, i<2^n → |x n i-x n (i+1)| < neutralMeshRatio^n) ∧
      (∀ i : ℕ, i≤2^n → L*neutralMeshRatio^n < x n i) := by
  let μ := neutralDyadicLaw hT
  haveI : IsProbabilityMeasure μ := neutral_dyadic_probability hT
  let q := neutralMeshRatio
  have hq : 0<q := by norm_num [q,neutralMeshRatio]
  obtain ⟨C,hC,edge⟩ := edge_tail hT
  let edges (n : ℕ) := ⋃ i : Fin (2^n), {x : ℕ → NeutralGrid | q^n≤|x n i-x n (i.val+1)|}
  have he (n : ℕ) : μ.real (edges n) ≤ (C*T^2)*(1/(2*q^4))^n := by
    refine (measureReal_iUnion_fintype_le (μ:=μ) _).trans ((Finset.sum_le_sum fun (i : Fin (2^n)) _ =>
      edge n i i.isLt _ (pow_pos hq n)).trans_eq ?_)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [div_pow,div_pow,one_pow,mul_pow,show (q^4)^n=(q^n)^4 by rw [←pow_mul,←pow_mul,Nat.mul_comm 4]]
    field_simp
  have a := eventually_small_union μ edges (mul_nonneg hC (sq_nonneg T)) (q:=1/(2*q^4))
    (by positivity) (by norm_num [q,neutralMeshRatio]) he
  obtain ⟨B,hB,tip⟩ := neutral_radius_small_mass
  let close (n : ℕ) := ⋃ i : Fin (2^n+1), {x : ℕ → NeutralGrid | x n i≤L*q^n}
  have hc (n : ℕ) : μ.real (close n) ≤ (2*B*L^5)*(2*q^5)^n := by
    have each (i : Fin (2^n+1)) :
        μ.real {x : ℕ → NeutralGrid | x n i≤L*q^n} ≤ B*(L*q^n)^5 := by
      let f := fun x : ℕ → NeutralGrid => x n i
      have mf : Measurable f := (measurable_pi_apply _).comp (measurable_pi_apply _)
      change μ.real (f ⁻¹' Iic (L*q^n))≤_
      rw [←map_measureReal_apply mf measurableSet_Iic,neutral_dyadic_radius hT n (i:=i.val) (by omega)]
      exact tip _ (mul_pos hL (pow_pos hq n))
    refine (measureReal_iUnion_fintype_le (μ:=μ) _).trans ((Finset.sum_le_sum fun i _ => each i).trans ?_)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_pow,
      Nat.cast_ofNat,Nat.cast_one]
    calc
      _ ≤ (2*2^n)*(B*(L*q^n)^5) := mul_le_mul_of_nonneg_right
        (by linarith [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=n)]) (by positivity)
      _ = _ := by simp only [mul_pow,←pow_mul]; ring_nf
  have b := eventually_small_union μ close (show 0≤2*B*L^5 by positivity) (q:=2*q^5)
    (by positivity) (by norm_num [q,neutralMeshRatio]) hc
  filter_upwards [a,b] with x h1 h2
  filter_upwards [h1,h2] with n hn hm
  exact ⟨fun i hi => lt_of_not_ge fun bad => hn (mem_iUnion.mpr ⟨⟨i,hi⟩,bad⟩),
    fun i hi => lt_of_not_ge fun bad => hm (mem_iUnion.mpr ⟨⟨i,by omega⟩,bad⟩)⟩

open private UV.OpticalPairVolume.prepared_weight_measure from UV.NeutralTipGroundKernel

/-- The outer Dirichlet wall bounds all grid samples on a common full-measure set. -/
theorem neutral_dyadic_in_interval {T : ℝ} (hT : 0<T) :
    ∀ᵐ x ∂neutralDyadicLaw hT, ∀ n i : ℕ, i≤2^n → x n i∈Ioo (0:ℝ) 1 := by
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro i
  by_cases hi : i≤2^n
  · have m : Measurable (fun x : ℕ → NeutralGrid => x n i) :=
      (measurable_pi_apply _).comp (measurable_pi_apply _)
    have ev : ∀ᵐ r ∂(neutralDyadicLaw hT).map (fun x => x n i),r∈Ioo (0:ℝ) 1 := by
      rw [neutral_dyadic_radius hT n hi,UV.OpticalPairVolume.prepared_weight_measure]
      exact (withDensity_absolutelyContinuous ..).ae_le
        (UV.ContinueCollarHSIdentity.radial_measure_eq_open ▸ ae_restrict_mem measurableSet_Ioo)
    exact (ae_of_ae_map m.aemeasurable ev).mono fun x hx _ => hx
  · simp [hi]

end UV.OpticalPairVolume
