import UV.RelativisticFlightRescale

/-! Full temporal end estimate on the same flight. Its constant depends only on the even order and slab duration. Only bounded deterministic interval primitives enter. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {m T:ℝ}

def timePrice (n:ℕ) (T:ℝ):=2^(2*n)*(1+K n T)
theorem timePrice_nn (n:ℕ) (T:ℝ):0≤timePrice n T:=by
  have k:=K_nn n T
  unfold timePrice;positivity

theorem power_split (x y:ℂ) (l:ℕ):‖x+y‖^l≤(2:ℝ)^l*(‖x‖^l+‖y‖^l):=by
  have a:‖x+y‖≤2*max ‖x‖ ‖y‖:=(norm_add_le ..).trans
    (by rw [two_mul];exact add_le_add (le_max_left ..) (le_max_right ..))
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) a l)
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total ‖x‖ ‖y‖ with b|b
  · rw [max_eq_right b];exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left b];exact le_add_of_nonneg_right (by positivity)

theorem temporal_even (hm:0<m) (h:0<T) (p:S)
    {f:ℝ→ℂ} (fm:Measurable f) (fi:Integrable f (slab T))
    {B:ℝ} (b:∀ t∈Icc 0 T,‖primitive T f t‖≤B) {n:ℕ} (hn:0<n):
    (∫⁻ w,‖temporal T p f w‖ₑ^(2*n) ∂law m T)≤
      ENNReal.ofReal (timePrice n T*(B*(1+‖p‖))^(2*n)):=by
  have bz:=b 0 ⟨le_rfl,h.le⟩
  have bp:0≤B:=(norm_nonneg _).trans bz
  let R:=B*(1+‖p‖)
  have rp:0≤R:=by unfold R;positivity
  have k:=K_nn n T
  simp_rw [←ofReal_norm_eq_enorm,←ENNReal.ofReal_pow (norm_nonneg _)]
  refine limit_bound (g:=fun i w=>ENNReal.ofReal (‖approxT T p f i w‖^(2*n)))
    (fun i=>((approxT_m T p fm i).norm.pow_const _).ennreal_ofReal)
    ((temporal_limit hm h p fi).mono fun w a=>ENNReal.tendsto_ofReal (a.norm.pow _)) ?_
  intro N
  let a:=fun i=>primitive T f (node T N (i+1))
  let D:=diffSum (node T N) a p (4^N)
  have A:∀ i,‖a i‖≤B:=by
    intro i
    rcases le_total (node T N (i+1)) T with l|l
    · exact b _ ⟨node_lo h _ _,l⟩
    simpa [a,primitive,Ioc_eq_empty (not_lt.mpr l)] using bp
  have u (w):‖approxT T p f N w‖^(2*n)≤2^(2*n)*(R^(2*n)+‖D w‖^(2*n)):=by
    rw [summation_step h fi]
    refine (power_split ..).trans ?_
    rw [norm_mul,Z_norm,mul_one]
    have l:‖primitive T f 0‖≤R:=bz.trans (le_mul_of_one_le_right bp (le_add_of_nonneg_right (norm_nonneg _)))
    exact mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ (norm_nonneg _) l _) le_rfl)
      (by positivity)
  refine (lintegral_mono fun w=>ENNReal.ofReal_le_ofReal (u w)).trans ?_
  have dm:Measurable (fun w=>ENNReal.ofReal (‖D w‖^(2*n))):=
    ((diffSum_m ..).norm.pow_const _).ennreal_ofReal
  have ep:0≤(2:ℝ)^(2*n):=by positivity
  simp_rw [ENNReal.ofReal_mul ep,ENNReal.ofReal_add (pow_nonneg rp _) (pow_nonneg (norm_nonneg _) _)]
  rw [lintegral_const_mul _ (measurable_const.add dm),lintegral_add_left measurable_const,
    lintegral_const,measure_univ,mul_one]
  refine (mul_le_mul' le_rfl (add_le_add le_rfl (diff_scaled hm h p N A hn))).trans_eq ?_
  rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_mul ep]
  congr 1
  unfold timePrice R;ring


end UV.Flight
