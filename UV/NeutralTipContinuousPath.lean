import UV.NeutralTipDyadicBounds
import UV.NeutralTipPathInterpolation
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Realization of the quartic stationary transitions on continuous radial
histories with an almost surely positive minimum over the entire slab. -/
noncomputable section
namespace UV.OpticalPairVolume
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology Classical
open UV.NeutralTipCharge

private abbrev Polygon := C(unitInterval,ℝ)
private abbrev Grids := ℕ → NeutralGrid
private abbrev q := neutralMeshRatio
private local instance : MeasurableSpace Polygon := borel _
private local instance : BorelSpace Polygon := ⟨rfl⟩
private local instance : MeasurableSpace C(ℝ,ℝ) := borel _
private local instance : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩
private def approxPath (x : Grids) (n : ℕ) := neutralGridPolygon n (x n)
private def limitPath (x : Grids) : Polygon := limUnder atTop (approxPath x)

private theorem path_limit {T : ℝ} (hT : 0<T) : ∀ᵐ x ∂neutralDyadicLaw hT,
    Tendsto (approxPath x) atTop (𝓝 (limitPath x)) ∧
    ∃ ε : ℝ, 0<ε ∧ ∀ s : unitInterval, (limitPath x) s∈Icc ε 1 := by
  filter_upwards [neutral_dyadic_nested hT,neutral_dyadic_in_interval hT,
    neutral_dyadic_oscillation_and_tip hT 8 (by norm_num)] with x nested wall good
  obtain ⟨N,hN⟩ := eventually_atTop.mp good
  let P := approxPath x
  have hq : 0<q := by norm_num [q,neutralMeshRatio]
  have lt : q<1 := by norm_num [q,neutralMeshRatio]
  have gap (j : ℕ) : dist (P (j+N)) (P ((j+1)+N)) ≤ q^(N+1)*q^j := by
    let k := j+N
    have g := (hN (k+1) (by dsimp [k]; omega)).1
    have z := neutral_polygon_refine k (x (k+1)) (pow_nonneg hq.le (k+1)) (fun i hi => (g i hi).le)
    rw [nested] at z
    change dist (P k) (P ((j+1)+N)) ≤ _
    rw [show j+1+N=k+1 by dsimp [k]; omega,←pow_add,show N+1+j=k+1 by dsimp [k]; omega]
    exact z
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q (q^(N+1)) lt gap)
  have allTime : Tendsto P atTop (𝓝 v) := (tendsto_add_atTop_iff_nat N).mp hv
  have val : limitPath x=v := allTime.limUnder_eq
  rw [val]
  refine ⟨allTime,q^N,pow_pos hq _,fun t => ⟨?_,?_⟩⟩
  · have d := dist_le_of_le_geometric_of_tendsto₀ q (q^(N+1)) lt gap hv
    simp only [zero_add] at d
    have pt := (ContinuousMap.dist_apply_le_dist (f:=P N) (g:=v) t).trans d
    rw [Real.dist_eq,show q^(N+1)/(1-q)=6*q^N by rw [pow_succ]; dsimp [q,neutralMeshRatio]; ring] at pt
    have low := (neutral_polygon_bounds N (x N) (a:=8*q^N) (b:=1)
      (fun i hi => ⟨((hN N le_rfl).2 i hi).le,(wall N i hi).2.le⟩) t).1
    change 8*q^N ≤ P N t at low
    linarith only [abs_le.mp pt |>.2,low,pow_pos hq N]
  · apply le_of_tendsto' ((continuous_eval_const t).tendsto v |>.comp allTime)
    intro n
    exact (neutral_polygon_bounds n (x n) (a:=0) (b:=1) (fun i hi =>
      ⟨(wall n i hi).1.le,(wall n i hi).2.le⟩) t).2

/-- Total representative of the polygon limit. Its value on the exceptional
null set is the constant one-half path. -/
private def observedPath (x : Grids) : Polygon :=
  if ∀ s, (limitPath x) s∈Ioc (0:ℝ) 1 then limitPath x else ContinuousMap.const _ (1/2)

private theorem observed_bounds (x : Grids) (s : unitInterval) : observedPath x s∈Ioc (0:ℝ) 1 := by
  unfold observedPath
  split
  · rename_i h
    exact h s
  · constructor <;> norm_num

private theorem observed_limit {T : ℝ} (hT : 0<T) : ∀ᵐ x ∂neutralDyadicLaw hT,
    Tendsto (approxPath x) atTop (𝓝 (observedPath x)) := by
  filter_upwards [path_limit hT] with x hx
  obtain ⟨ε,hε,b⟩ := hx.2
  rw [observedPath,if_pos (fun s => ⟨hε.trans_le (b s).1,(b s).2⟩)]
  exact hx.1

private theorem observed_measurable {T : ℝ} (hT : 0<T) : AEMeasurable observedPath (neutralDyadicLaw hT) := by
  apply aemeasurable_of_tendsto_metrizable_ae' (f:=fun n (x : Grids) => approxPath x n) _
    (observed_limit hT)
  exact fun n => ((neutral_polygon_continuous n).measurable.comp (measurable_pi_apply n)).aemeasurable

private theorem observed_nodes {T : ℝ} (hT : 0<T) : ∀ᵐ x ∂neutralDyadicLaw hT,
    ∀ (n i : ℕ) (s : unitInterval), i≤2^n → (2:ℝ)^n*(s:ℝ)=i → observedPath x s=x n i := by
  filter_upwards [observed_limit hT,neutral_dyadic_nested hT] with x hx nest
  intro n i s hi hs
  have same (j : ℕ) : x (j+n) (2^j*i)=x n i := by
    induction j with
    | zero => simp
    | succ j ih =>
      have e := congrFun (nest (j+n)) (2^j*i)
      change x ((j+n)+1) (2*(2^j*i))=x (j+n) (2^j*i) at e
      rw [show j+1+n=j+n+1 by omega,pow_succ',Nat.mul_assoc,e,ih]
  have eqn (j : ℕ) : approxPath x (j+n) s=x n i := by
    rw [approxPath,neutral_polygon_node (i:=2^j*i),same]
    · exact pow_add (2:ℕ) j n ▸ Nat.mul_le_mul_left _ hi
    · rw [pow_add,mul_assoc,hs]
      push_cast
      rfl
  have ev := (continuous_eval_const s).tendsto (observedPath x) |>.comp hx
  exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat n).mpr ev)
    (tendsto_const_nhds.congr fun j => (eqn j).symm)

private def timeCoordinate (T : ℝ) : C(ℝ,unitInterval) :=
  ⟨fun t => projIcc 0 1 zero_le_one ((T-t)/T),
    continuous_projIcc.comp ((continuous_const.sub continuous_id).div_const T)⟩

private def recorded (T : ℝ) (x : Grids) : RadialHistory T :=
  ⟨(observedPath x).comp (timeCoordinate T),fun t _ => (observed_bounds x (timeCoordinate T t)).1⟩

private theorem recorded_measurable {T : ℝ} (hT : 0<T) :
    AEMeasurable (recorded T) (neutralDyadicLaw hT) := by
  change @AEMeasurable Grids (RadialHistory T) (borel (RadialHistory T)) _ (recorded T) (neutralDyadicLaw hT)
  rw [show borel (RadialHistory T)=MeasurableSpace.comap Subtype.val (borel C(ℝ,ℝ)) from borel_comap]
  exact ((ContinuousMap.continuous_precomp (Z:=ℝ) (timeCoordinate T)).measurable.comp_aemeasurable
    (observed_measurable hT)).subtype_mk

/-- Radial histories with positive radius on the entire closed slab, in
chronological slab time. The path is extended constantly outside the slab. -/
def neutralContinuousRadialLaw {T : ℝ} (hT : 0<T) : Measure (RadialHistory T) :=
  (neutralDyadicLaw hT).map (recorded T)

theorem neutral_continuous_radial_probability {T : ℝ} (hT : 0<T) :
    IsProbabilityMeasure (neutralContinuousRadialLaw hT) := by
  letI := neutral_dyadic_probability hT
  exact Measure.isProbabilityMeasure_map (recorded_measurable hT)

theorem neutral_continuous_radial_wall {T : ℝ} (hT : 0<T) :
    ∀ᵐ r ∂neutralContinuousRadialLaw hT, ∀ t ∈ Icc 0 T,r.val t ≤ 1 := by
  let A := {r : RadialHistory T | ∀ t ∈ Icc 0 T,r.val t≤1}
  have closed : IsClosed A := by
    rw [show A=⋂ t ∈ Icc 0 T,{r : RadialHistory T | r.val t≤1} from Set.ext fun _ => by simp [A]]
    exact isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_le ((continuous_eval_const _).comp continuous_subtype_val) continuous_const
  exact (ae_map_iff (recorded_measurable hT) closed.measurableSet).mpr (.of_forall fun x t _ =>
    (observed_bounds x _).2)

private def unitNode (n i : ℕ) (hi : i≤2^n) : unitInterval :=
  ⟨i/(2:ℝ)^n,div_nonneg (Nat.cast_nonneg _) (by positivity),
    (div_le_one (by positivity)).mpr (by exact_mod_cast hi)⟩

private theorem unit_node_eq (n i : ℕ) (hi : i≤2^n) :
    (2:ℝ)^n*(unitNode n i hi : ℝ)=i := by
  change (2:ℝ)^n*(i/(2:ℝ)^n)=_
  field_simp

/-- Every finite dyadic observation of the continuous law has the full
Friedrichs Markov grid law. Coordinates count backwards from the final
endpoint of the slab. -/
theorem neutral_continuous_radial_grid {T : ℝ} (hT : 0<T) (n : ℕ) :
    (neutralContinuousRadialLaw hT).map (fun r => fun i : Fin (2^n+1) =>
      r.val (T-T*(i.val:ℝ)/(2:ℝ)^n)) =
    (neutralDyadicGrid T n).map (fun p => fun i : Fin (2^n+1) => p i) := by
  let read := fun r : RadialHistory T => fun i : Fin (2^n+1) => r.val (T-T*(i.val:ℝ)/(2:ℝ)^n)
  have m : Measurable read := measurable_pi_lambda _ fun i =>
    ((continuous_eval_const _).comp continuous_subtype_val).measurable
  have mc : Measurable (fun p : NeutralGrid => fun i : Fin (2^n+1) => p i) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply _
  rw [neutralContinuousRadialLaw,m.aemeasurable.map_map_of_aemeasurable (recorded_measurable hT),
    ←neutral_dyadic_grid_law hT n,Measure.map_map mc (measurable_pi_apply _)]
  apply Measure.map_congr
  filter_upwards [observed_nodes hT] with x hx
  funext i
  let z := unitNode n i.val (by omega)
  have e : (T-(T-T*(i.val:ℝ)/(2:ℝ)^n))/T=(z:ℝ) := by
    change _=(i.val:ℝ)/(2:ℝ)^n
    field_simp [hT.ne']
    ring
  have readAt : timeCoordinate T (T-T*(i.val:ℝ)/(2:ℝ)^n)=z := by
    change projIcc 0 1 zero_le_one _=_
    rw [e,projIcc_of_mem zero_le_one z.property]
  change observedPath x (timeCoordinate T _)=x n i
  rw [readAt]
  exact hx n i z (by omega) (unit_node_eq n i _)

private def nearbyIndex (s : unitInterval) (n : ℕ) := ⌊(2:ℝ)^n*(s:ℝ)⌋₊

private theorem near_le (s : unitInterval) (n : ℕ) : nearbyIndex s n≤2^n := by
  have lim := (Nat.floor_le (mul_nonneg (by positivity : 0≤(2:ℝ)^n) s.property.1)).trans
    (mul_le_of_le_one_right (by positivity) s.property.2)
  apply Nat.cast_le (α:=ℝ) |>.mp
  simpa only [nearbyIndex,Nat.cast_pow,Nat.cast_ofNat] using lim

private def nearNode (s : unitInterval) (n : ℕ) := unitNode n _ (near_le s n)

private theorem near_tendsto (s : unitInterval) : Tendsto (nearNode s) atTop (𝓝 s) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) (g:=fun n : ℕ => (1/2:ℝ)^n) _ (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num) (by norm_num))
  intro n
  have a := Nat.floor_le (mul_nonneg (by positivity : 0≤(2:ℝ)^n) s.property.1)
  have b := Nat.lt_floor_add_one ((2:ℝ)^n*(s:ℝ))
  have pos : 0<(2:ℝ)^n := by positivity
  rw [Real.dist_eq]
  change |(nearbyIndex s n:ℝ)/(2:ℝ)^n-(s:ℝ)|≤_
  change |(nearbyIndex s n:ℝ)/(2:ℝ)^n-(s:ℝ)|≤(1/2:ℝ)^n
  rw [div_pow,one_pow,abs_le]
  unfold nearbyIndex
  constructor <;> field_simp <;> linarith

private theorem observed_marginal {T : ℝ} (hT : 0<T) (s : unitInterval) :
    (neutralDyadicLaw hT).map (fun x => observedPath x s) = quarticRadiusLaw neutralChargeDensity := by
  let μ := neutralDyadicLaw hT
  letI := neutral_dyadic_probability hT
  letI := neutral_density_data.1
  have m (t : unitInterval) : AEMeasurable (fun x => observedPath x t) μ :=
    (continuous_eval_const t).measurable.comp_aemeasurable (observed_measurable hT)
  haveI := Measure.isProbabilityMeasure_map (m s)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (m s) f.continuous.aestronglyMeasurable]
  let A := fun n (x : Grids) => f (observedPath x (nearNode s n))
  have e (n : ℕ) : (∫ x,A n x ∂μ)=∫ r, f r ∂quarticRadiusLaw neutralChargeDensity := by
    let i := nearbyIndex s n
    have hp (x : Grids) (hx : ∀ (n i : ℕ) (s : unitInterval), i≤2^n → (2:ℝ)^n*(s:ℝ)=i →
        observedPath x s=x n i) : A n x=f (x n i) :=
      congrArg f (hx n i (nearNode s n) (near_le s n) (unit_node_eq n i _))
    rw [integral_congr_ae ((observed_nodes hT).mono hp),←neutral_dyadic_radius hT n (near_le s n)]
    exact (integral_map (((measurable_pi_apply i).comp (measurable_pi_apply n)).aemeasurable)
      f.continuous.aestronglyMeasurable).symm
  have lim : Tendsto (fun n => ∫ x,A n x ∂μ) atTop (𝓝 (∫ x,f (observedPath x s) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    · exact fun n => (f.continuous.measurable.comp_aemeasurable (m (nearNode s n))).aestronglyMeasurable
    · exact integrable_const _
    · exact fun _ => .of_forall fun _ => f.norm_coe_le_norm _
    · exact .of_forall fun x => (f.continuous.comp (observedPath x).continuous).continuousAt.tendsto.comp (near_tendsto s)
  exact tendsto_nhds_unique lim (tendsto_const_nhds.congr fun n => (e n).symm)

/-- At every deterministic time, the positive continuous history has
exactly the normalized quartic radius law used by the one-hop estimate. -/
theorem neutral_continuous_radial_marginal {T : ℝ} (hT : 0<T) (t : ℝ) :
    (neutralContinuousRadialLaw hT).map (fun r => r.val t)=quarticRadiusLaw neutralChargeDensity := by
  have m : Measurable (fun r : RadialHistory T => r.val t) :=
    ((continuous_eval_const _).comp continuous_subtype_val).measurable
  rw [neutralContinuousRadialLaw,m.aemeasurable.map_map_of_aemeasurable (recorded_measurable hT)]
  exact observed_marginal hT (timeCoordinate T t)

end UV.OpticalPairVolume
