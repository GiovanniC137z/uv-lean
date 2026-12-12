import UV.NeutralFinishBlock
import UV.NeutralFinishMesh
import UV.NeutralFinishQuadrature

/-! Ground-state Feynman–Kac formula for the actual neutral cell,
including a bounded measurable radial test at the initial endpoint. -/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Topology
open private UV.SeamAngular.node UV.SeamAngular.node_mem UV.SeamAngular.node_diff UV.SeamAngular.mesh_zero from UV.ContinueSeamClockLimit
open private cap_transfer step_ctr step_mul from UV.NeutralFinishLimit
open private cap_continuous tilt tilt_nonpos tilt_limit tilt_small endpoint_grid_evaluation from UV.NeutralFinishPaths
open private readout readout_pair from UV.NeutralFinishGrid
open private apply_real_smul from UV.NeutralTipGridClock
open private cell_gauss_potential_measurable radialFormInverse radial_form_inverse_selfAdjoint
  cell_coulomb_form_positive from UV.NeutralTipCellCoulombForm
open private UV.NeutralTipMaxwell.lattice_coulomb_nonneg from UV.NeutralTipLattice
private abbrev Op := RadialL2→L[ℂ]RadialL2
private abbrev P := neutralFriedrichsHeat
private abbrev u := neutralPreparedMode
private abbrev E := neutralFrequency^2

open private select_law selectBlock meas_block from UV.NeutralFinishBlock
open private mesh_vacuum from UV.NeutralFinishMesh
open private window_tilt from UV.NeutralFinishQuadrature
open private tilt_measurable from UV.NeutralFinishFK
open private meas_readout from UV.NeutralFinishGrid

/-- Truncate the time interval without altering the continuous representative. -/
def neutralRadialPrefix {T t : ℝ} (le : t≤T) (p : RadialHistory T) : RadialHistory t :=
  ⟨p.val,fun s hs => p.property s ⟨hs.1,hs.2.trans le⟩⟩

private abbrev node := UV.SeamAngular.node
private def block {T : ℝ} (H V : ℝ→ℝ) (n m k : ℕ) (p : RadialHistory T) :=
  H (p.val (node T n (m+k)))*exp (∑ i ∈ Finset.range k,tilt V (T/2^n) (p.val (node T n (m+i))))

private theorem block_data {T : ℝ} (H V : ℝ→ℝ) (mH : Measurable H) (m : Measurable V)
    {D : ℝ} (bH : ∀ r,H r∈Icc 0 D) (n j k : ℕ) :
    Measurable (@block T H V n j k) ∧ ∀ p : RadialHistory T,block H V n j k p ∈ Icc 0 D := by
  constructor
  · unfold block
    refine (mH.comp ((continuous_eval_const _).comp continuous_subtype_val).measurable).mul
      (Measurable.exp (Finset.measurable_fun_sum _ ?_))
    exact fun i _ => (tilt_measurable m _).comp ((continuous_eval_const _).comp continuous_subtype_val).measurable
  intro p
  refine ⟨mul_nonneg (bH _).1 (exp_nonneg _), (mul_le_of_le_one_right (bH _).1 ?_).trans (bH _).2⟩
  exact exp_le_one_iff.mpr (Finset.sum_nonpos fun i _ => tilt_nonpos ..)

private theorem block_law {T : ℝ} (ht : 0<T) (n m k : ℕ) (le : m+k≤2^n) :
    (neutralContinuousRadialLaw ht).map (fun p => fun i => p.val (node T n (m+min i k))) =
      neutralGridLaw (T/2^n) k := by
  let idx := fun i => (⟨m+min i k,by omega⟩ : Fin (2^n+1))
  let read := fun p : RadialHistory T => fun i : Fin (2^n+1) => p.val (node T n i.val)
  let sample := fun p : NeutralGrid => fun i : Fin (2^n+1) => p i
  let R := fun p : Fin (2^n+1)→ℝ => fun i => p (idx i)
  have mr : Measurable R := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have mp : Measurable sample := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have mr' : Measurable read := measurable_pi_lambda _ fun i =>
    ((continuous_eval_const _).comp continuous_subtype_val).measurable
  have law : (neutralContinuousRadialLaw ht).map read = (neutralDyadicGrid T n).map sample :=
    neutral_continuous_radial_grid ht n
  change (neutralContinuousRadialLaw ht).map (R ∘ read)=_
  rw [←Measure.map_map mr mr',law,Measure.map_map mr mp]
  change (neutralGridLaw _ (2^n)).map (selectBlock m k)=_
  have eq : 2^n-m-k+k+m=2^n := by omega
  simpa only [eq] using select_law (show 0<T/2^n by positivity) m k (2^n-m-k)

private theorem block_identity {T : ℝ} (ht : 0<T) (H V : ℝ→ℝ) (mH : Measurable H) (m : Measurable V)
    {D : ℝ} (bH : ∀ r,H r∈Icc 0 D) (v : RadialL2)
    (hv : ∀ᵐ r ∂radialMeasure,v r=(H r:ℂ)*u r)
    (M : Op) (rep : ∀ f : RadialL2, ∀ᵐ r ∂radialMeasure,M f r=(V r:ℂ)*f r)
    (n i k : ℕ) (le : i+k≤2^n) (sm : ∀ r,T/2^n*V r∈Icc (0:ℝ) (1/2)) :
    (↑(∫ p,block H V n i k p ∂neutralContinuousRadialLaw ht):ℂ) =
      (exp (k*(T/2^n)*E):ℂ)*⟪v,exp (T/2^n*E) • (P (T/2^n)*((1-(T/2^n) • M)*P (T/2^n))^k) u⟫ := by
  let h := T/2^n
  have hh : 0<h := by unfold h; positivity
  have wr (f : RadialL2) : ∀ᵐ r ∂radialMeasure,(1-h • M : Op) f r=(exp (tilt V h r):ℂ)*f r := by
    filter_upwards [step_mul rep h f] with r hr
    have a : h*V r∈Icc (0:ℝ) (1/2) := sm r
    rw [hr,tilt_small a,exp_log (by linarith [a.2])]
  have init : ∀ᵐ r ∂radialMeasure,(exp (h*E) • P h u) r = ((r^2*UV.OpticalCurrentCone.neutralProfile r*1:ℝ):ℂ) := by
    have eq : exp (h*E) • P h u=u := by
      unfold u neutralPreparedMode P
      rw [apply_real_smul,neutral_ground_fixed_time hh,smul_comm,smul_smul (exp (h*E)) (exp (-(h*E))),
        ←exp_add,add_neg_cancel,exp_zero,one_smul]
    rw [eq]
    simpa only [mul_one] using neutral_prepared_mode_coe
  have q := readout_pair (tilt V) (tilt_measurable m) H mH bH hh
    (fun r => (tilt_nonpos V h r).trans zero_le_one) _ wr v hv k
    (f:=fun _ => 1) init measurable_const (fun _ => zero_le_one) (C:=1) (fun _ => le_rfl)
  have mr := meas_readout (tilt V) (tilt_measurable m) H mH h k (measurable_const (a:=(1:ℝ)))
  have ms : Measurable (fun p : RadialHistory T => fun j => p.val (node T n (i+min j k))) :=
    measurable_pi_lambda _ fun _ => ((continuous_eval_const _).comp continuous_subtype_val).measurable
  rw [←block_law ht n i k le,lintegral_map mr ms] at q
  obtain ⟨me,bd⟩ := block_data (T:=T) H V mH m bH n i k
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun p => (bd p).1) me.aestronglyMeasurable]
  refine Eq.trans ?_ q
  congr 2
  apply lintegral_congr
  intro p
  simp only [readout,min_self,mul_one,block]
  congr 3
  apply Finset.sum_congr rfl
  intro j hj
  rw [min_eq_left (Finset.mem_range.mp hj).le]

private theorem bounded_block_fk {T a b d : ℝ} (ht : 0<T) (hd : 0<d) (H V : ℝ→ℝ) (mH : Measurable H) (m : Measurable V)
    {D C : ℝ} (bH : ∀ r,H r∈Icc 0 D) (bd : ∀ r,V r∈Icc 0 C)
    (v : RadialL2) (hv : ∀ᵐ r ∂radialMeasure,v r=(H r:ℂ)*u r)
    (M : Op) (rep : ∀ f : RadialL2, ∀ᵐ r ∂radialMeasure,M f r=(V r:ℂ)*f r)
    (R : Op) (hr : 0≤R) (rel : complexNeutralGreen*(1-M*R)=R)
    (cv : ∀ p : RadialHistory T,ContinuousOn (fun s => V (p.val s)) (Icc 0 T))
    (i k : ℕ→ℕ) (cap : ∀ n,i n+k n≤2^n)
    (ea : Tendsto (fun n => node T n (i n + k n)) atTop (𝓝 a))
    (eb : Tendsto (fun n => node T n (i n)) atTop (𝓝 b))
    (dur : Tendsto (fun n => (k n:ℝ)*(T/2^n)) atTop (𝓝 d))
    (ep : ∀ᵐ p ∂neutralContinuousRadialLaw ht,Tendsto (fun n => H (p.val (node T n (i n+k n)))) atTop (𝓝 (H (p.val a)))) :
    ⟪v,cfc (inverseHeat d) R u⟫ =
      (exp (-(d*E)):ℂ) * ↑(∫ p,H (p.val a)*exp (-(∫ s in a..b,V (p.val s)))
        ∂neutralContinuousRadialLaw ht) := by
  let μ := neutralContinuousRadialLaw ht
  letI : IsProbabilityMeasure μ := neutral_continuous_radial_probability ht
  let h (n : ℕ) := T/2^n
  have sm : Tendsto (fun n : ℕ => h n*C) atTop (𝓝 0) := by
    simpa using (UV.SeamAngular.mesh_zero T).mul_const C
  have ctr : ∀ᶠ n : ℕ in atTop, ‖(1-(h n) • M)*P (h n)‖≤1 := by
    filter_upwards [sm.eventually_lt_const zero_lt_one] with n hn
    have p : 0<h n := by unfold h; positivity
    apply step_ctr rep p
    exact .of_forall fun r => ⟨mul_nonneg p.le (bd r).1,
      (mul_le_mul_of_nonneg_left (bd r).2 p.le).trans hn.le⟩
  have pw' := mesh_vacuum hd hr rel h k (fun _ => by unfold h; positivity)
    (UV.SeamAngular.mesh_zero T) dur ctr
  have ez : Tendsto (fun n => exp (h n*E)) atTop (𝓝 1) := by
    simpa only [zero_mul,exp_zero] using (Real.continuous_exp.continuousAt.tendsto.comp ((UV.SeamAngular.mesh_zero T).mul_const E))
  have lhs := ((Complex.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp
    (dur.mul_const E)).mul ((innerSL ℂ v).continuous.continuousAt.tendsto.comp (ez.smul pw'))
  rw [one_smul] at lhs
  have rhs : Tendsto (fun n => ∫ p,block H V n (i n) (k n) p ∂μ) atTop
      (𝓝 (∫ p,H (p.val a)*exp (-(∫ s in a..b,V (p.val s))) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => D)
    · exact fun n => (block_data H V mH m bH n (i n) (k n)).1.aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact .of_forall fun p => by
        have q := (block_data H V mH m bH n (i n) (k n)).2 p
        rw [Real.norm_of_nonneg q.1]
        exact q.2
    filter_upwards [ep] with p ep'
    have tilt := window_tilt ht bd p (cv p) (fun n l => node T n (i n+l)) k
      (fun n => (Nat.le_add_left _ _).trans (cap n))
      (fun n l hl => UV.SeamAngular.node_mem ht ((Nat.add_le_add_left hl _).trans (cap n)))
      (fun n l => UV.SeamAngular.node_diff T n (i n+l)) ea eb
    exact ep'.mul (Real.continuous_exp.continuousAt.tendsto.comp tilt)
  have smooth := Complex.continuous_ofReal.continuousAt.tendsto.comp rhs
  have agree : (exp (d*E):ℂ)*⟪v,cfc (inverseHeat d) R u⟫ =
      ↑(∫ p,H (p.val a)*exp (-(∫ s in a..b,V (p.val s))) ∂μ) := by
    apply tendsto_nhds_unique _ smooth
    apply lhs.congr'
    have small : Tendsto (fun n => h n*C) atTop (𝓝 0) := by
      simpa using (UV.SeamAngular.mesh_zero T).mul_const C
    filter_upwards [small.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)] with n hn
    apply (block_identity ht H V mH m bH v hv M rep n (i n) (k n) (cap n) ?_).symm
    have p : 0≤h n := by unfold h; positivity
    exact fun r => ⟨mul_nonneg p (bd r).1,(mul_le_mul_of_nonneg_left (bd r).2 p).trans hn.le⟩
  rw [←agree,←mul_assoc,←Complex.ofReal_mul,←exp_add,neg_add_cancel,exp_zero,Complex.ofReal_one,one_mul]


private theorem floor_block {T d : ℝ} (ht : 0<T) (hd : 0<d) (le : d≤T) :
    ∃ k : ℕ→ℕ,(∀ n,k n≤2^n) ∧ Tendsto (fun n => (k n:ℝ)*(T/2^n)) atTop (𝓝 d) := by
  let h (n : ℕ) := T/2^n
  let k := fun n => ⌊d/h n⌋₊
  have hp (n) : 0<h n := by unfold h; positivity
  have b (n) : (k n:ℝ)*h n ≤ d := (le_div_iff₀ (hp n)).mp
    (Nat.floor_le (div_nonneg hd.le (hp n).le))
  refine ⟨k,?_,?_⟩
  · intro n
    have q := (mul_le_mul_iff_left₀ (hp n)).mp (show (k n:ℝ)*h n ≤ 2^n*h n from
      (b n).trans (by unfold h;rw [mul_div_cancel₀ _ (by positivity)];exact le))
    exact_mod_cast q
  have l : Tendsto (fun n => d-h n) atTop (𝓝 d) := by simpa using (UV.SeamAngular.mesh_zero T).const_sub d
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds (fun n => by
    have q : d<((k n:ℝ)+1)*h n := (div_lt_iff₀ (hp n)).mp (Nat.lt_floor_add_one _)
    linarith only [q]) b

private theorem full_block_fk {T a c t : ℝ} (hT : 0<T) (ht : 0<t) (ha : 0≤a) (hac : a≤c) (hc : c≤T)
    (b : CellBasis) (z : Spatial) (e : ℝ)
    (f : ℝ→ℝ) (mf : Measurable f) {C : ℝ} (cap : ∀ r,f r∈Icc 0 C) (v : RadialL2)
    (hv : ∀ᵐ r ∂radialMeasure,v r=(f r:ℂ)*neutralPreparedMode r)
    (i k : ℕ→ℕ) (len : ∀ n,i n+k n≤2^n)
    (ea : Tendsto (fun n => node T n (i n + k n)) atTop (𝓝 a))
    (eb : Tendsto (fun n => node T n (i n)) atTop (𝓝 c))
    (dur : Tendsto (fun n => (k n:ℝ)*(T/2^n)) atTop (𝓝 t))
    (ep : ∀ᵐ p ∂neutralContinuousRadialLaw hT,Tendsto (fun n => f (p.val (node T n (i n+k n)))) atTop (𝓝 (f (p.val a)))) :
    ⟪neutralPreparedMode,neutralCellCoulombHeat b z e t v⟫ =
      (exp (-(t*neutralFrequency^2)):ℂ) *
      ↑(∫ p,f (p.val a)*exp (-(e^2*(∫ s in a..c,neutralCellGaussPotential b z (p.val s))))
        ∂neutralContinuousRadialLaw hT) := by
  let μ := neutralContinuousRadialLaw hT
  letI : IsProbabilityMeasure μ := neutral_continuous_radial_probability hT
  let L := fun V : ℝ→ℝ => fun p : RadialHistory T =>
    f (p.val a)*exp (-(e^2*(∫ s in a..c,V (p.val s))))
  let g := neutralCellGaussPotential b z
  let gN := fun (N : ℕ) r => min (g r) N
  have bounded (N : ℕ) : ⟪v,neutralCellCappedCoulombHeat b z N e t u⟫ =
      (exp (-(t*E)):ℂ) * ↑(∫ p,L (gN N) p ∂μ) := by
    let V := fun r => min (neutralCellGaussPotential b z r) (N:ℝ)
    let W := fun r => e^2*V r
    have m : Measurable W := ((cell_gauss_potential_measurable b z).min measurable_const).const_mul _
    have bd (r) : W r∈Icc 0 (e^2*N) := by
      have nn : 0≤neutralCellGaussPotential b z r := div_nonneg
        (tsum_nonneg (UV.NeutralTipMaxwell.lattice_coulomb_nonneg _ _ _)) (box_volume_pos b).le
      exact ⟨mul_nonneg (sq_nonneg _) (le_min nn (Nat.cast_nonneg _)),
        mul_le_mul_of_nonneg_left (min_le_right ..) (sq_nonneg _)⟩
    obtain ⟨M,rep,hr,rel⟩ := cap_transfer b z e N
    have lim := bounded_block_fk hT ht f W mf m cap bd v hv M rep _ hr rel
      (fun p => continuousOn_const.mul (continuous_min.comp_continuousOn
        ((cap_continuous hT b z p).prodMk continuousOn_const))) i k len ea eb dur ep
    rw [neutralCellCappedCoulombHeat,lim]
    congr 2
    apply integral_congr_ae
    exact .of_forall fun p => by
      dsimp only [W,V,L,gN,g]
      rw [intervalIntegral.integral_const_mul]
  have rhs : Tendsto (fun N => ∫ p,L (gN N) p ∂μ) atTop (𝓝 (∫ p,L g p ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
    · intro N
      have ev : Continuous (fun x : RadialHistory T × ℝ => x.1.val x.2) :=
        continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      have m : Measurable (fun x : RadialHistory T × ℝ => gN N (x.1.val x.2)) :=
        ((cell_gauss_potential_measurable b z).min measurable_const).comp ev.measurable
      have h := (m.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc a c))).measurable
      unfold L
      simp only [intervalIntegral.integral_of_le hac]
      exact ((mf.comp ((continuous_eval_const _).comp continuous_subtype_val).measurable).mul
        ((h.const_mul (e^2)).neg.exp)).aestronglyMeasurable
    · exact integrable_const _
    · intro N
      exact ae_of_all _ fun p => by
        have nn : 0≤∫ s in a..c,gN N (p.val s) := by
          apply intervalIntegral.integral_nonneg hac
          intro s _
          exact le_min (div_nonneg (tsum_nonneg (UV.NeutralTipMaxwell.lattice_coulomb_nonneg _ _ _))
            (box_volume_pos b).le) (Nat.cast_nonneg N)
        unfold L
        rw [Real.norm_of_nonneg (mul_nonneg (cap _).1 (exp_pos _).le)]
        exact (mul_le_of_le_one_right (cap _).1
          (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) nn)))).trans (cap _).2
    exact ae_of_all _ fun p => by
      obtain ⟨D,bd⟩ := isCompact_Icc.exists_bound_of_continuousOn (cap_continuous hT b z p)
      obtain ⟨N,hn⟩ := exists_nat_ge D
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn'
      unfold L
      congr 4
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hac]
      intro s hs
      exact (min_eq_left (((le_abs_self _).trans (bd s ⟨ha.trans hs.1,hs.2.trans hc⟩)).trans
        (hn.trans (by exact_mod_cast hn')))).symm
  let I := (innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ RadialL2 u)
  have lhs := I.continuous.continuousAt.tendsto.comp (neutral_cell_coulomb_heat_cap_limit b z e t)
  have full : ⟪v,neutralCellCoulombHeat b z e t u⟫ =
      (exp (-(t*E)):ℂ) * ↑(∫ p,L g p ∂μ) := tendsto_nhds_unique (lhs.congr bounded)
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp rhs).const_mul _)
  have sa : (neutralCellCoulombHeat b z e t).adjoint=neutralCellCoulombHeat b z e t :=
    (show IsSelfAdjoint (neutralCellCoulombHeat b z e t) from cfc_predicate _ _).star_eq
  have final := congrArg (fun w : ℂ => conj w) full
  dsimp only at final
  rw [inner_conj_symm,←(neutralCellCoulombHeat b z e t).adjoint_inner_right,sa,
    map_mul,Complex.conj_ofReal,Complex.conj_ofReal] at final
  exact final

/-- Prefix transfer under the original longer stationary preparation. -/
theorem neutral_cell_radial_window_fk {T t : ℝ} (hT : 0<T) (ht : 0<t) (le : t≤T)
    (b : CellBasis) (z : Spatial) (e : ℝ) (f : ℝ→ℝ) (mf : Measurable f) {C : ℝ}
    (cap : ∀ r,f r∈Icc 0 C) (v : RadialL2)
    (hv : ∀ᵐ r ∂radialMeasure,v r=(f r:ℂ)*neutralPreparedMode r) :
    ⟪neutralPreparedMode,neutralCellCoulombHeat b z e t v⟫ =
      (exp (-(t*neutralFrequency^2)):ℂ) *
      ↑(∫ p,f (p.val 0)*exp (-(e^2*neutralRadialOccupation (neutralCellGaussPotential b z)
        (neutralRadialPrefix le p))) ∂neutralContinuousRadialLaw hT) := by
  obtain ⟨k,hk,dur⟩ := floor_block hT ht le
  let i := fun n => 2^n-k n
  have eq (n) : i n+k n=2^n := Nat.sub_add_cancel (hk n)
  have z0 (n) : node T n (i n+k n)=0 := by simp [node,UV.SeamAngular.node,eq]
  apply full_block_fk hT ht le_rfl ht.le le b z e f mf cap v hv i k (fun n => (eq n).le)
    (tendsto_const_nhds.congr fun n => (z0 n).symm) _ dur
  · exact .of_forall fun p => tendsto_const_nhds.congr fun n => by rw [z0]
  apply dur.congr
  intro n
  unfold node UV.SeamAngular.node i
  rw [Nat.cast_sub (hk n)]
  push_cast
  field_simp
  ring

/-- The post-creation interval can start at any strictly interior time.
The test need only be continuous on the physical radial interval. -/
theorem neutral_cell_radial_suffix_fk {T s : ℝ} (hT : 0<T) (hs : s∈Ioo 0 T)
    (b : CellBasis) (z : Spatial) (e : ℝ) (f : ℝ→ℝ) (mf : Measurable f)
    (cf : ContinuousOn f (Ioc 0 1)) {C : ℝ} (cap : ∀ r,f r∈Icc 0 C) (v : RadialL2)
    (hv : ∀ᵐ r ∂radialMeasure,v r=(f r:ℂ)*neutralPreparedMode r) :
    ⟪neutralPreparedMode,neutralCellCoulombHeat b z e (T-s) v⟫ =
      (exp (-((T-s)*neutralFrequency^2)):ℂ) *
      ↑(∫ p,f (p.val s)*exp (-(e^2*(∫ t in s..T,neutralCellGaussPotential b z (p.val t))))
        ∂neutralContinuousRadialLaw hT) := by
  obtain ⟨k,hk,dur⟩ := floor_block hT (sub_pos.mpr hs.2) (sub_le_self T hs.1.le)
  have ea : Tendsto (fun n => node T n (0+k n)) atTop (𝓝 s) := by
    have x := dur.const_sub T
    rw [sub_sub_cancel] at x
    apply x.congr
    intro n
    rw [zero_add,node,UV.SeamAngular.node]
    ring
  apply full_block_fk hT (sub_pos.mpr hs.2) hs.1.le hs.2.le le_rfl b z e f mf cap v hv
    (fun _ => 0) k (by simpa using hk) ea _ dur
  · filter_upwards [neutral_continuous_radial_wall hT] with p wall
    have ck : ContinuousOn (fun t => f (p.val t)) (Icc 0 T) :=
      cf.comp p.val.continuous.continuousOn (fun t h => ⟨p.property _ h,wall t h⟩)
    exact (ck s ⟨hs.1.le,hs.2.le⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ea,.of_forall fun n =>
        UV.SeamAngular.node_mem hT (by simpa using hk n)⟩)
  exact tendsto_const_nhds.congr fun n => by simp [node,UV.SeamAngular.node]

end UV.OpticalPairVolume
