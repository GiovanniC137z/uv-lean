import UV.ZeroMassSubtract

/-! An operator norm integral for the positive recoil correction. We use the same elementary arctangent primitive as the private scalar calculation in InvariantMassSpectator, now for any strictly positive spectral gap. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ComplexConjugate InnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Real

theorem trace_scalar {a : ℝ} (ha : 0<a) :
    let f := fun t : ℝ => sqrt t/(a+t)^2
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), f t)=π/(2*sqrt a) := by
  intro f
  let s := sqrt a
  have hs : 0<s := sqrt_pos.mpr ha
  let F := fun t : ℝ => arctan (sqrt t/s)/s-sqrt t/(a+t)
  have hc : ContinuousWithinAt F (Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    exact ((continuous_arctan.comp (continuous_sqrt.div_const s)).div_const s).continuousAt.sub
      (continuous_sqrt.continuousAt.div (continuous_const.add continuous_id).continuousAt (by simpa using ha.ne'))
  have hd (t : ℝ) (ht : t∈Ioi 0) : HasDerivAt F (f t) t := by
    have ht' : 0<t := ht
    have hrt := hasDerivAt_sqrt ht'.ne'
    have h := (((hrt.div_const s).arctan).div_const s).sub
      (hrt.div ((hasDerivAt_id t).const_add a) (by dsimp; positivity))
    convert h using 1
    dsimp [f]
    have hsa : s^2=a := sq_sqrt ha.le
    have hst : (sqrt t)^2=t := sq_sqrt ht'.le
    have hv := sqrt_pos.mpr ht'
    generalize he : sqrt t = v at hv hst ⊢
    rw [←hsa,←hst]
    have hd' : s^2+v^2≠0 := by positivity
    field_simp [hs.ne',hv.ne',hd']
    ring
  have htop : Tendsto sqrt atTop atTop := by
    rw [show sqrt = (fun x : ℝ => x^(1/2:ℝ)) from funext sqrt_eq_rpow]
    exact tendsto_rpow_atTop (by norm_num)
  have hsmall : Tendsto (fun t : ℝ => sqrt t/(a+t)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (tendsto_inv_atTop_zero.comp htop)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using div_nonneg (sqrt_nonneg _) (by linarith)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      change sqrt t/(a+t) ≤ (sqrt t)⁻¹
      rw [←one_div,div_le_div_iff₀ (add_pos ha ht) (sqrt_pos.mpr ht)]
      nlinarith [sq_sqrt ht.le]
  have ht : Tendsto F atTop (𝓝 (π/(2*s))) := by
    have h := ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (htop.atTop_div_const hs)).div_const s
    convert h.sub hsmall using 1
    ring
  have hn (t : ℝ) (_ : t∈Ioi 0) : 0≤f t := div_nonneg (sqrt_nonneg _) (sq_nonneg _)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hn ht,?_⟩
  simpa only [F,sqrt_zero,zero_div,arctan_zero,sub_zero] using integral_Ioi_of_hasDerivAt_of_nonneg hc hd hn ht


variable {gap g q : ℝ} (D : Massive E gap) (χ : E) (hg : 0≤g) (hχ : ‖χ‖=1) (hq : 0≤q)

def roof (gap g q t : ℝ) := g * (√t/(gap+q+t)^2)

theorem roof_int (hp : 0<gap) (g : ℝ) (hq : 0≤q) :
    IntegrableOn (roof gap g q) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ),roof gap g q t) = π*(g/(2*√(gap+q))) := by
  have hi := trace_scalar (add_pos_of_pos_of_nonneg hp hq)
  refine ⟨hi.1.const_mul _,?_⟩
  unfold roof
  rw [integral_const_mul,hi.2]
  ring

theorem Massive.kernel_cont (q : ℝ) : Continuous (D.kernel χ hg q) := by
  exact continuous_sqrt.smul ((D.res_cont.comp (continuous_const.add continuous_id)).sub
    ((D.coupled χ hg).res_cont.comp (continuous_const.add continuous_id)))

include hχ hq

theorem Massive.kernel_bound {t : ℝ} (ht : 0<t) :
    ‖D.kernel χ hg q t‖ ≤ roof gap g q t := by
  have hu := add_nonneg hq ht.le
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold roof; positivity)
  intro f
  change ‖√t • (D.res (q+t) f - (D.coupled χ hg).res (q+t) f)‖ ≤ _
  rw [D.res_eq hu,(D.coupled χ hg).res_eq hu,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (D.rank_norm χ hg hu hχ f) (sqrt_nonneg _)).trans_eq ?_
  rw [←add_assoc gap q t,roof,inv_pow]
  ring

theorem Massive.kernel_int : IntegrableOn (D.kernel χ hg q) (Ioi 0) := by
  apply (roof_int D.pos g hq).1.mono' (D.kernel_cont χ hg q).aestronglyMeasurable
  exact (ae_restrict_mem measurableSet_Ioi).mono fun _ ht => D.kernel_bound χ hg hχ hq ht

def Massive.recoil (q : ℝ) :=
  π⁻¹ • ∫ t in Ioi (0:ℝ), D.kernel χ hg q t

theorem Massive.recoil_bound : ‖D.recoil χ hg q‖ ≤ g/(2*√(gap+q)) := by
  obtain ⟨hi,he⟩ := roof_int D.pos g hq
  rw [recoil,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ pi_pos,←he]
  exact norm_integral_le_of_norm_le hi ((ae_restrict_mem measurableSet_Ioi).mono
    fun _ ht => D.kernel_bound χ hg hχ hq ht)

theorem Massive.square_difference {x y : E} (h : D.graph x y) :
    ∃ u v,D.root q x u ∧ (D.coupled χ hg).root q x v ∧ v-u = D.recoil χ hg q x := by
  obtain ⟨hu,hv,_,he⟩ := D.subtract_core χ hg hq h
  refine ⟨_,_,hu,hv,?_⟩
  unfold recoil
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.integral_apply (D.kernel_int χ hg hχ hq),he,
    inv_smul_smul₀ pi_ne_zero]

end UV.MassShell