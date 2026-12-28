import UV.ZeroShellChannels

/-! The specified scalar Jacobi preparation, with one independent displacement law per relative coordinate. Its squared norm is one on the full disjoint union of the channels. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology ComplexConjugate RealInnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

open UV.InvariantMass Real
open scoped ENNReal

def profileNorm (L : ℝ) := ∫ k,profile L k^2

def singleWave (L : ℝ) (k : Spatial) := profile L k / √(profileNorm L)

def packet (L : ℝ) (c : ℕ → ℂ) (x : Channels) : ℂ :=
  c x.1 * (∏ i, (singleWave L (x.2 i) : ℂ))

theorem packet_meas (L : ℝ) (c : ℕ → ℂ) : Measurable (packet L c) := by
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  have hm : Measurable (fun k : Relative n => packet L c ⟨n,k⟩) := by
    change Measurable (fun k : Relative n => c n * ∏ i,(singleWave L (k i):ℂ))
    apply Measurable.const_mul
    apply Finset.measurable_prod
    intro i _
    exact Complex.continuous_ofReal.measurable.comp
      (((profile_measurable L).div_const _).comp (measurable_pi_apply i))
  exact hm hs

variable {L : ℝ} (hL : 0<L) {c : ℕ → ℂ} (hc : HasSum (fun n => ‖c n‖^2) 1)

include hL

theorem single_square :
    Integrable (fun k => singleWave L k^2) ∧ (∫ k,singleWave L k^2)=1 := by
  have hi := profile_square_integrable hL
  have hp : 0 < profileNorm L := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) hi).2
    rw [show Function.support (fun p => profile L p^2) = univ from
      eq_univ_iff_forall.mpr (fun p => (sq_pos_of_pos (profile_pos L p)).ne')]
    exact Measure.measure_univ_pos.mpr (NeZero.ne _)
  simp only [singleWave,div_pow,sq_sqrt hp.le]
  exact ⟨hi.div_const _,(integral_div _ _).trans (div_self hp.ne')⟩

theorem packet_channel (c : ℕ → ℂ) (n : ℕ) :
    let f := fun k : Relative n => ‖packet L c ⟨n,k⟩‖^2
    Integrable f ∧ (∫ k,f k)=‖c n‖^2 := by
  intro f
  have he (k : Relative n) : f k = ‖c n‖^2 * ∏ i,singleWave L (k i)^2 := by
    simp only [f,packet,norm_mul,norm_prod,Complex.norm_real,Real.norm_eq_abs,mul_pow,
      ←Finset.prod_pow,sq_abs]
  have hi : Integrable (fun k : Relative n => ∏ i,singleWave L (k i)^2) :=
    Integrable.fintype_prod (f:=fun _ k => singleWave L k^2) (μ:=fun _ => volume)
      (fun _ => (single_square hL).1)
  rw [show f = _ from funext he]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,integral_fintype_prod_volume_eq_prod
    (fun _ : Fin (n+1) => fun k => singleWave L k^2)]
  simp [(single_square hL).2]

include hc

theorem packet_norm : eLpNorm (packet L c) 2 total = 1 := by
  have hi : (∫⁻ x,ENNReal.ofReal (‖packet L c x‖^2) ∂total)=1 := by
    rw [total,lintegral_sum_measure]
    have he : ∑' n,ENNReal.ofReal (‖c n‖^2)=1 := by
      rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hc.summable,hc.tsum_eq,
        ENNReal.ofReal_one]
    refine Eq.trans (tsum_congr ?_) he
    intro n
    rw [lintegral_map (((packet_meas L c).norm.pow_const 2).ennreal_ofReal)
      (continuous_sigmaMk (σ:=Relative) (i:=n)).measurable]
    obtain ⟨hi,he⟩ := packet_channel hL c n
    rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun k => sq_nonneg _),he]
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat,←ofReal_norm_eq_enorm,
    ←ENNReal.ofReal_pow (norm_nonneg _),hi,ENNReal.one_rpow]

theorem packet_mem : MemLp (packet L c) 2 total :=
  ⟨(packet_meas L c).aestronglyMeasurable,by rw [packet_norm hL hc]; norm_num⟩

end UV.MassShell