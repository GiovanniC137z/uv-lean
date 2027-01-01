import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic

/-! Relative coincidences on a ball, eq. (11.258). The integrand uses
extended nonnegative powers so a zero linear map really does diverge.
Take the quotient by the common kernel and split into dyadic shells. -/

noncomputable section
namespace UV.EditionRanks
open MeasureTheory MeasureTheory.Measure Set Filter Metric Module
open scoped ENNReal Topology

variable {ι : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : ι → Type}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]

def joint (B : ∀ i, E →ₗ[ℝ] F i) (S : Finset ι) : E →ₗ[ℝ] (∀ i : S, F i.val) :=
  LinearMap.pi fun i => B i.val

def rank (B : ∀ i, E →ₗ[ℝ] F i) (S : Finset ι) : ℕ :=
  finrank ℝ (LinearMap.range (joint B S))

def density (B : ∀ i, E →ₗ[ℝ] F i) (a : ι → ℝ) (S : Finset ι) (x : E) : ℝ≥0∞ :=
  ∏ i ∈ S, ENNReal.ofReal ‖B i x‖ ^ (-a i)

variable {B : ∀ i, E →ₗ[ℝ] F i} {a : ι → ℝ} {S : Finset ι}
omit [FiniteDimensional ℝ E] in
private theorem positive (ha : ∀ i, 0 < a i) (x : E) : 0 < density B a S x := by
  refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
  simp only [ne_eq, ENNReal.rpow_eq_zero_iff, ENNReal.ofReal_ne_top, false_and, or_false]
  exact fun h => (not_lt.mpr (neg_nonpos.mpr (ha i).le)) h.2

omit [FiniteDimensional ℝ E] in
private theorem homogeneous (B : ∀ i, E →ₗ[ℝ] F i) (a : ι → ℝ) (S : Finset ι)
    (x : E) {r : ℝ} (hr : 0 < r) :
    density B a S (r • x) = ENNReal.ofReal r ^ (-(∑ i ∈ S, a i)) * density B a S x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [density]
  | @insert i T hi ih =>
    unfold density at *
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi, ih, map_smul,
      norm_smul, Real.norm_eq_abs, abs_of_pos hr, ENNReal.ofReal_mul hr.le,
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, neg_add,
      ENNReal.rpow_add _ _ (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top]
    ac_rfl

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]

private theorem meas (B : ∀ i, E →ₗ[ℝ] F i) (a : ι → ℝ) (S : Finset ι) :
    Measurable (density B a S) := by
  exact Finset.measurable_prod _ fun i _ =>
    (B i).continuous_of_finiteDimensional.norm.measurable.ennreal_ofReal.pow_const _

private theorem scale (μ : Measure E) [IsAddHaarMeasure μ]
    (B : ∀ i, E →ₗ[ℝ] F i) (a : ι → ℝ) (S : Finset ι)
    (U : Set E) (hU : MeasurableSet U) {r : ℝ} (hr : 0 < r)
    (V : Set E) (hV : (fun x : E => r • x) ⁻¹' U = V) :
    (∫⁻ x in U, density B a S x ∂μ) =
      ENNReal.ofReal r ^ ((finrank ℝ E : ℝ) - ∑ i ∈ S, a i) *
        (∫⁻ x in V, density B a S x ∂μ) := by
  have he := setLIntegral_map (μ := μ) hU (meas B a S)
    (show Measurable fun x : E => r • x from (continuous_const.smul continuous_id).measurable)
  rw [map_addHaar_smul μ hr.ne', restrict_smul, lintegral_smul_measure, hV,
    abs_of_pos (inv_pos.mpr (pow_pos hr _)), ENNReal.ofReal_inv_of_pos (pow_pos hr _),
    ENNReal.ofReal_pow hr.le] at he
  simp_rw [homogeneous B a S _ hr] at he
  rw [lintegral_const_mul _ (meas B a S)] at he
  have hr' := ENNReal.ofReal_ne_zero_iff.mpr hr
  rw [sub_eq_add_neg, ENNReal.rpow_add _ _ hr' ENNReal.ofReal_ne_top, ENNReal.rpow_natCast,
    mul_assoc, ← he, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ hr')
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top), one_mul]

private theorem half_scale (μ : Measure E) [IsAddHaarMeasure μ]
    (B : ∀ i, E →ₗ[ℝ] F i) (a : ι → ℝ) (S : Finset ι) (R : ℝ) :
    (∫⁻ x in closedBall 0 (1/2 * R), density B a S x ∂μ) =
      ENNReal.ofReal (1/2) ^ ((finrank ℝ E : ℝ) - ∑ i ∈ S, a i) *
        (∫⁻ x in closedBall 0 R, density B a S x ∂μ) := by
  apply scale μ B a S _ measurableSet_closedBall (by norm_num)
  ext x
  simp [mem_closedBall, dist_zero_right, norm_smul]

private theorem necessary [Nontrivial E] (ha : ∀ i, 0 < a i) {R : ℝ} (hr : 0 < R)
    (h : (∫⁻ x in closedBall 0 R, density B a S x ∂μ) < ⊤) :
    ∑ i ∈ S, a i < (finrank ℝ E : ℝ) := by
  by_contra! hn
  let f := density B a S
  let U := closedBall (0:E) (1/2 * R)
  let V := ball (0:E) R \ U
  have hV : IsOpen V := isOpen_ball.sdiff isClosed_closedBall
  obtain ⟨x,hx⟩ := exists_norm_eq E (show (0:ℝ) ≤ 3/4 * R by positivity)
  have hp : 0 < μ V := hV.measure_pos μ ⟨x, by
    simp only [V, U, Set.mem_diff, mem_ball, mem_closedBall, dist_zero_right, hx, not_le]
    constructor <;> linarith⟩
  have hv : (∫⁻ x in V, f x ∂μ) ≠ 0 := by
    intro hz
    have hh := (lintegral_eq_zero_iff (meas B a S)).mp hz
    have hj : (μ.restrict V) univ = 0 := by
      convert ae_iff.mp hh using 2
      exact Set.eq_univ_of_forall (fun y => (positive (B := B) (S := S) ha y).ne') |>.symm
    rw [restrict_apply_univ] at hj
    exact hp.ne' hj
  have hd : Disjoint U V := disjoint_sdiff_right
  have hsub : U ∪ V ⊆ closedBall (0:E) R := union_subset
    (closedBall_subset_closedBall (by linarith)) (Set.diff_subset.trans ball_subset_closedBall)
  have hle := lintegral_mono_set (μ := μ) (f := f) hsub
  rw [lintegral_union hV.measurableSet hd] at hle
  have hsmall : (∫⁻ x in U, f x ∂μ) < ⊤ := lt_of_le_of_lt (le_trans le_self_add hle) h
  have he := lt_of_lt_of_le (ENNReal.lt_add_right hsmall.ne hv) hle
  have hl : 1 ≤ ENNReal.ofReal (1/2) ^ ((finrank ℝ E : ℝ) - ∑ i ∈ S, a i) := by
    simpa using ENNReal.rpow_le_rpow_of_exponent_ge
      (show ENNReal.ofReal (1/2) ≤ 1 by norm_num) (sub_nonpos.mpr hn)
  change (∫⁻ x in closedBall 0 (1/2 * R), density B a S x ∂μ) < _ at he
  rw [half_scale] at he
  exact he.not_ge (le_mul_of_one_le_left' hl)

private theorem summation [Nontrivial E] (μ : Measure E) [IsAddHaarMeasure μ]
    (B : ∀ i, E →ₗ[ℝ] F i) (a : ι → ℝ) (S : Finset ι)
    (hs : ∑ i ∈ S, a i < (finrank ℝ E : ℝ)) {R : ℝ} (hr : 0 < R)
    (h : (∫⁻ x in closedBall 0 R \ ball 0 (1/2*R), density B a S x ∂μ) < ⊤) :
    (∫⁻ x in closedBall 0 R, density B a S x ∂μ) < ⊤ := by
  let f := density B a S
  let U := fun r : ℝ => closedBall (0:E) (r*R) \ ball 0 (r*(1/2*R))
  let V := closedBall (0:E) R \ ball 0 (1/2*R)
  let q := ((finrank ℝ E : ℝ) - ∑ i ∈ S, a i)
  let p := ENNReal.ofReal (1/2) ^ q
  have hp : p < 1 := by
    simpa [p,q] using ENNReal.rpow_lt_rpow_of_exponent_gt
      (show 0 < ENNReal.ofReal (1/2) by norm_num)
      (show ENNReal.ofReal (1/2) < 1 by norm_num) (sub_pos.mpr hs)
  have hh (n : ℕ) : (∫⁻ x in U ((1/2)^n), f x ∂μ) = p ^ n * ∫⁻ x in V, f x ∂μ := by
    have hr' : 0 < (1/2:ℝ)^n := by positivity
    have hpre : (fun x : E => ((1/2 : ℝ)^n) • x) ⁻¹' U ((1/2)^n) = V := by
      ext x
      simp only [U,V,mem_preimage,Set.mem_diff,mem_closedBall,mem_ball,dist_zero_right,
        norm_smul, Real.norm_eq_abs,abs_of_pos hr',mul_le_mul_iff_right₀ hr',
        mul_lt_mul_iff_right₀ hr']
    rw [scale μ B a S _ (measurableSet_closedBall.diff measurableSet_ball) hr' _ hpre,
      ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2), ← ENNReal.rpow_natCast_mul,
      mul_comm (n:ℝ), ENNReal.rpow_mul_natCast]
  have hsub : closedBall (0:E) R ⊆ {0} ∪ ⋃ n : ℕ, U ((1/2)^n) := by
    intro x hx
    by_cases hzero : x = 0
    · exact Or.inl hzero
    have hx' : ‖x‖ ≤ R := by simpa [mem_closedBall] using hx
    obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near_of_lt_one (div_pos (norm_pos_iff.mpr hzero) hr)
      ((div_le_one hr).mpr hx') (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    refine Or.inr (mem_iUnion.mpr ⟨n, ?_⟩)
    simp only [U,Set.mem_diff,mem_closedBall,mem_ball,dist_zero_right,not_lt]
    exact ⟨(div_le_iff₀ hr).mp h₂, by simpa [pow_succ,mul_assoc] using ((lt_div_iff₀ hr).mp h₁).le⟩
  refine lt_of_le_of_lt ((lintegral_mono_set hsub).trans (lintegral_union_le f _ _)) ?_
  rw [ENNReal.add_lt_top]
  refine ⟨by simp,lt_of_le_of_lt (lintegral_iUnion_le _ f) ?_⟩
  simp_rw [hh, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hp)) h

/-- Finiteness on a neighborhood of the origin. -/
def near (μ : Measure E) (f : E → ℝ≥0∞) : Prop :=
  ∃ U ∈ 𝓝 (0:E), (∫⁻ x in U, f x ∂μ) < ⊤

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [IsAddHaarMeasure μ] in
private theorem near_closed {f : E → ℝ≥0∞} :
    near μ f ↔ ∃ R : ℝ, 0 < R ∧ (∫⁻ x in closedBall 0 R, f x ∂μ) < ⊤ := by
  constructor
  · rintro ⟨U,hU,h⟩
    obtain ⟨R,hR,hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
    exact ⟨R,hR,lt_of_le_of_lt (lintegral_mono_set hr) h⟩
  · rintro ⟨R,hR,hr⟩
    exact ⟨_,closedBall_mem_nhds _ hR,hr⟩

private theorem near_all (h : near μ (density B a S)) (R : ℝ) (hr : 0 < R) :
    (∫⁻ x in closedBall 0 R, density B a S x ∂μ) < ⊤ := by
  obtain ⟨t,ht,h⟩ := near_closed.mp h
  have hd := div_pos hr ht
  rw [scale μ B a S _ measurableSet_closedBall hd (closedBall 0 t) (by
    ext x
    simp only [mem_preimage, mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hd]
    conv_lhs => rhs; rw [← div_mul_cancel₀ R ht.ne']
    exact mul_le_mul_iff_right₀ hd)]
  refine ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr ?_) h
  simp [ENNReal.rpow_eq_top_iff, ENNReal.ofReal_ne_zero_iff.mpr hd]

private theorem near_change {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (ν : Measure X)
    [IsAddHaarMeasure ν] (e : X ≃L[ℝ] E) {f : E → ℝ≥0∞} (hf : Measurable f) :
    near ν (f ∘ e) ↔ near μ f := by
  have : IsAddHaarMeasure (ν.map e) := e.isAddHaarMeasure_map ν
  obtain ⟨c,hc,hfin,he⟩ : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ν.map e = c • μ := by
    refine ⟨addHaarScalarFactor (ν.map e) μ, ?_, ENNReal.coe_ne_top, isAddLeftInvariant_eq_smul _ _⟩
    simpa only [ne_eq, ENNReal.coe_eq_zero] using
      (addHaarScalarFactor_pos_of_isAddHaarMeasure (ν.map e) μ).ne'
  have hmap (U : Set E) (hU : MeasurableSet U) :
      (∫⁻ x in e ⁻¹' U, (f ∘ e) x ∂ν) = c * (∫⁻ y in U, f y ∂μ) := by
    simp only [Function.comp_apply]
    rw [← setLIntegral_map hU hf e.continuous.measurable, he, restrict_smul, lintegral_smul_measure,
      smul_eq_mul]
  constructor
  · intro h
    obtain ⟨R,hr,hR⟩ := near_closed.mp h
    let U := e.symm ⁻¹' closedBall 0 R
    have hu : U ∈ 𝓝 (0:E) := e.symm.continuous.continuousAt.preimage_mem_nhds
      (by rw [map_zero]; exact closedBall_mem_nhds _ hr)
    have hp : e ⁻¹' U = closedBall 0 R := by ext x; simp [U]
    refine ⟨U,hu, ENNReal.lt_top_of_mul_ne_top_right ?_ hc⟩
    rw [← hmap _ (measurableSet_closedBall.preimage e.symm.continuous.measurable),hp]
    exact hR.ne
  · intro h
    obtain ⟨R,hr,hR⟩ := near_closed.mp h
    refine ⟨e ⁻¹' closedBall 0 R, e.continuous.continuousAt.preimage_mem_nhds (by
      rw [map_zero]; exact closedBall_mem_nhds _ hr), ?_⟩
    rw [hmap _ measurableSet_closedBall]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hfin) hR

omit [BorelSpace E] in
private theorem near_prod {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (ν : Measure X)
    [IsAddHaarMeasure ν] {f : E → ℝ≥0∞} (hf : Measurable f) :
    near (ν.prod μ) (fun z => f z.2) ↔ near μ f := by
  haveI := FiniteDimensional.proper ℝ X
  rw [near_closed,near_closed]
  refine exists_congr fun r => and_congr_right fun hr => ?_
  have hp : closedBall (0 : X × E) r = (closedBall 0 r) ×ˢ (closedBall 0 r) := by
    ext z
    simp [mem_closedBall, Prod.norm_def]
  rw [hp, setLIntegral_prod (fun z : X × E => f z.2) (hf.comp measurable_snd).aemeasurable]
  change (∫⁻ _x in closedBall (0:X) r, (∫⁻ y in closedBall 0 r, f y ∂μ) ∂ν) < ⊤ ↔ _
  rw [setLIntegral_const,mul_comm]
  exact ⟨fun h => ENNReal.lt_top_of_mul_ne_top_right h.ne (measure_closedBall_pos ν _ hr).ne',
    fun h => ENNReal.mul_lt_top measure_closedBall_lt_top h⟩

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem rank_reduce {K : Submodule ℝ E} (hc : IsCompl (LinearMap.ker (joint B S)) K)
    {T : Finset ι} (ht : T ⊆ S) :
    rank (fun i => (B i).domRestrict K) T = rank B T := by
  unfold rank
  suffices h : LinearMap.range (joint (fun i => (B i).domRestrict K) T) = LinearMap.range (joint B T) by rw [h]
  apply le_antisymm
  · rintro z ⟨x,rfl⟩
    exact ⟨x.val,rfl⟩
  · rintro z ⟨x,rfl⟩
    have h : x ∈ LinearMap.ker (joint B S) ⊔ K := hc.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨y,hy,u,hu,rfl⟩ := Submodule.mem_sup.mp h
    refine ⟨⟨u,hu⟩,funext fun i => ?_⟩
    have hi : B i.val y = 0 := congrFun (LinearMap.mem_ker.mp hy) ⟨i.val,ht i.property⟩
    change B i.val u = B i.val (y+u)
    rw [map_add,hi,zero_add]

private theorem near_reduce {K : Submodule ℝ E} (hc : IsCompl (LinearMap.ker (joint B S)) K)
    (a : ι → ℝ) :
    near μ (density B a S) ↔
      near addHaar (density (fun i => (B i).domRestrict K) a S) := by
  let M := LinearMap.ker (joint B S)
  let e := (Submodule.prodEquivOfIsCompl M K hc).toContinuousLinearEquiv
  have he : density B a S ∘ e =
      fun z => density (fun i => (B i).domRestrict K) a S z.2 := by
    funext z
    apply Finset.prod_congr rfl
    intro i hi
    have hm : B i z.1 = 0 := congrFun (LinearMap.mem_ker.mp z.1.property) ⟨i,hi⟩
    change ENNReal.ofReal ‖B i (z.1.val + z.2.val)‖ ^ (-a i) = _
    rw [map_add,hm,zero_add]
    rfl
  rw [← near_change ((addHaar : Measure M).prod addHaar) e (meas B a S),he]
  exact near_prod _ (meas _ _ _)

omit [IsAddHaarMeasure μ] in
private theorem reduce_one (ha : ∀ i, 0 < a i) (h : near μ (density B a S))
    {i : ι} [DecidableEq ι] (hi : i ∈ S) : near μ (density B a (S.erase i)) := by
  obtain ⟨U,hU,hf⟩ := h
  let V : Set E := {x | ‖B i x‖ < 1}
  have hv : IsOpen V := isOpen_lt (B i).continuous_of_finiteDimensional.norm continuous_const
  have hn : V ∈ 𝓝 (0:E) := hv.mem_nhds (by simp [V])
  refine ⟨U ∩ V,inter_mem hU hn,lt_of_le_of_lt ((setLIntegral_mono (meas B a S) ?_).trans
    (lintegral_mono_set inter_subset_left)) hf⟩
  intro x hx
  have hle : ENNReal.ofReal ‖B i x‖ ≤ 1 := by
    exact ENNReal.ofReal_le_one.mpr (show ‖B i x‖ < 1 from hx.2).le
  have hge : 1 ≤ ENNReal.ofReal ‖B i x‖ ^ (-a i) := by
    simpa using ENNReal.rpow_le_rpow_of_exponent_ge hle (neg_nonpos.mpr (ha i).le)
  exact (le_mul_of_one_le_left' hge).trans_eq (Finset.mul_prod_erase S (fun j => ENNReal.ofReal ‖B j x‖ ^ (-a j)) hi)

private theorem annulus [DecidableEq ι] (μ : Measure E) [IsAddHaarMeasure μ]
    (B : ∀ i, E →ₗ[ℝ] F i) (ha : ∀ i, 0 < a i) (S : Finset ι)
    (hinj : Function.Injective (joint B S))
    (ih : ∀ i ∈ S, near μ (density B a (S.erase i))) :
    (∫⁻ x in closedBall (0:E) 1 \ ball 0 (1/2*1), density B a S x ∂μ) < ⊤ := by
  haveI := FiniteDimensional.proper ℝ E
  let U := closedBall (0:E) 1 \ ball 0 (1/2*1)
  have hU : IsCompact U := (isCompact_closedBall _ _).diff isOpen_ball
  refine hU.induction_on (p := fun V => (∫⁻ x in V, density B a S x ∂μ) < ⊤) (by simp)
    (fun _ _ hs hf => lt_of_le_of_lt (lintegral_mono_set hs) hf)
    (fun _ _ h k => lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.mpr ⟨h,k⟩)) ?_
  intro x hx
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ S, B i x ≠ 0 := by
    by_contra! h
    have he : x = 0 := hinj (by rw [map_zero]; exact funext fun i => h i.val i.property)
    exact hx.2 (by simp [he])
  let r := ‖B i x‖/2
  let V := {y | r < ‖B i y‖}
  have hr : 0 < r := half_pos (norm_pos_iff.mpr hi')
  have hv : IsOpen V := isOpen_lt continuous_const (B i).continuous_of_finiteDimensional.norm
  have hn : V ∈ 𝓝 x := hv.mem_nhds (half_lt_self (norm_pos_iff.mpr hi'))
  refine ⟨V ∩ U,inter_mem (mem_nhdsWithin_of_mem_nhds hn) self_mem_nhdsWithin, ?_⟩
  let A := ENNReal.ofReal r ^ (-a i)
  have hA : A ≠ ⊤ := by simp [A, ENNReal.rpow_eq_top_iff, ENNReal.ofReal_ne_zero_iff.mpr hr]
  have hbound : ∀ y ∈ V ∩ U, density B a S y ≤ A * density B a (S.erase i) y := by
    intro y hy
    unfold density
    rw [← Finset.mul_prod_erase _ _ hi]
    apply mul_le_mul_right'
    unfold A
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
    exact ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal (show r < ‖B i y‖ from hy.1).le) (ha i).le
  refine lt_of_le_of_lt (setLIntegral_mono (measurable_const.mul (meas B a _)) hbound) ?_
  rw [lintegral_const_mul _ (meas B a _)]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hA) (lt_of_le_of_lt
    (lintegral_mono_set (fun _ hy => hy.2.1)) (near_all (ih i hi) 1 zero_lt_one))

private theorem inj_necessary (ha : ∀ i, 0 < a i) (hS : S.Nonempty)
    (h : near μ (density B a S)) : ∑ i ∈ S, a i < (finrank ℝ E : ℝ) := by
  obtain ⟨R,hr,h⟩ := near_closed.mp h
  rcases subsingleton_or_nontrivial E with hE|hE
  · obtain ⟨i,hi⟩ := hS
    classical
    have hz (x : E) : density B a S x = ⊤ := by
      have hx : x = 0 := Subsingleton.elim _ _
      unfold density
      rw [← Finset.mul_prod_erase _ _ hi, hx, map_zero, norm_zero, ENNReal.ofReal_zero,
        ENNReal.zero_rpow_of_neg (neg_neg_of_pos (ha i)), ENNReal.top_mul]
      exact (positive (S := S.erase i) (B := B) ha 0).ne'
    simp_rw [hz] at h
    rw [setLIntegral_const,ENNReal.top_mul (measure_closedBall_pos μ _ hr).ne'] at h
    exact (lt_irrefl _ h).elim
  · exact necessary ha hr h

private theorem necessary_all [DecidableEq ι] (ha : ∀ i, 0 < a i)
    (h : near μ (density B a S)) (T : Finset ι) (ht : T ⊆ S) (hn : T.Nonempty) :
    ∑ i ∈ T, a i < (rank B T : ℝ) := by
  have hm : near μ (density B a T) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases he : T = S
      · rwa [he]
      obtain ⟨i,hi,hnot⟩ := Finset.exists_of_ssubset (show T ⊂ S from ⟨ht,fun q => he (Finset.Subset.antisymm ht q)⟩)
      exact ih _ (Finset.erase_ssubset hi) (reduce_one ha h hi) (Finset.subset_erase.mpr ⟨ht,hnot⟩)
  obtain ⟨K,hc⟩ := Submodule.exists_isCompl (LinearMap.ker (joint B T))
  have hj : Function.Injective (joint (fun i => (B i).domRestrict K) T) :=
    LinearMap.injective_domRestrict_iff.mpr hc.symm.inf_eq_bot
  rw [← rank_reduce hc (Finset.Subset.refl T), rank, LinearMap.finrank_range_of_inj hj]
  exact inj_necessary ha hn ((near_reduce hc a).mp hm)

private theorem sufficient (μ : Measure E) [IsAddHaarMeasure μ]
    (B : ∀ i, E →ₗ[ℝ] F i) (ha : ∀ i, 0 < a i) (S : Finset ι)
    (h : ∀ T ⊆ S, T.Nonempty → ∑ i ∈ T, a i < (rank B T : ℝ)) :
    near μ (density B a S) := by
  classical
  induction S using Finset.strongInductionOn generalizing E with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨K,hc⟩ := Submodule.exists_isCompl (LinearMap.ker (joint B S))
      let B' := fun i => (B i).domRestrict K
      have hj : Function.Injective (joint B' S) :=
        LinearMap.injective_domRestrict_iff.mpr hc.symm.inf_eq_bot
      have hs := h S (Finset.Subset.refl S) hn
      rw [← rank_reduce hc (Finset.Subset.refl S),rank,LinearMap.finrank_range_of_inj hj] at hs
      haveI : Nontrivial K := finrank_pos_iff.mp (show 0 < finrank ℝ K by
        exact_mod_cast (Finset.sum_pos (fun i _ => ha i) hn).trans hs)
      apply (near_reduce hc a).mpr
      refine near_closed.mpr ⟨1,zero_lt_one,
        summation _ B' a S hs zero_lt_one (annulus _ B' ha S hj ?_)⟩
      intro i hi
      apply ih _ (Finset.erase_ssubset hi) _ B'
      intro T hT ht
      have ht' := hT.trans (Finset.erase_subset _ _)
      rw [rank_reduce hc ht']
      exact h _ ht' ht
    · haveI := FiniteDimensional.proper ℝ E
      rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      refine near_closed.mpr ⟨1,zero_lt_one,?_⟩
      simpa [density] using (measure_closedBall_lt_top (μ := μ) (x := (0:E)) (r := 1))

/-- Eq. (11.258), for an arbitrary finite family of real linear maps on a
finite-dimensional normed space. The rank is that of their vertical stack.
Equality for even one nonempty subset forces divergence. -/
theorem ball_rank_criterion (μ : Measure E) [IsAddHaarMeasure μ]
    (B : ∀ i, E →ₗ[ℝ] F i) (ha : ∀ i, 0 < a i) (S : Finset ι)
    {R : ℝ} (hr : 0 < R) :
    (∫⁻ x in ball 0 R, density B a S x ∂μ) < ⊤ ↔
      ∀ T ⊆ S, T.Nonempty → ∑ i ∈ T, a i < (rank B T : ℝ) := by
  classical
  exact ⟨fun h => necessary_all ha ⟨_,ball_mem_nhds _ hr,h⟩,
    fun h => lt_of_le_of_lt (lintegral_mono_set ball_subset_closedBall)
      (near_all (sufficient μ B ha S h) R hr)⟩

end UV.EditionRanks
