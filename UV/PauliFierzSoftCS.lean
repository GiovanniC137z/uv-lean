import UV.PauliFierzEnergyDensity
import UV.PauliFierzCharge

/-! Energy-weighted Cauchy–Schwarz on a photon slot. The singular origin is null for the actual photon law. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

theorem freq_pos : ∀ᵐ k ∂photon,0<freq k:=by
  have h:∀ᵐ k ∂light,k≠0:=
    by rw [ae_iff];apply withDensity_absolutelyContinuous;simp
  rw [photon,Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const freq_m)]
  filter_upwards [h] with k hk
  exact .of_forall fun _=>norm_pos_iff.mpr hk

theorem sqrt_product {F G:Mode→ℝ} (a:Integrable F photon) (b:Integrable G photon)
    (p:∀ k,0≤F k) (q:∀ k,0≤G k):
    (∫ k,√(F k)*√(G k) ∂photon)^2≤(∫ k,F k ∂photon)*(∫ k,G k ∂photon):=by
  have one {f:Mode→ℝ} (i:Integrable f photon) (h:∀ k,0≤f k) :
      MemLp (fun k=>√(f k)) 2 photon:=by
    apply (memLp_two_iff_integrable_sq_norm
      (Real.continuous_sqrt.comp_aestronglyMeasurable i.aestronglyMeasurable)).mpr
    simpa only [Function.comp_apply,Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt (h _)] using i
  have u:=integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall fun k=>sqrt_nonneg (F k)) (.of_forall fun k=>sqrt_nonneg (G k))
    (by simpa using one a p) (by simpa using one b q)
  simp only [rpow_two,←sqrt_eq_rpow,sq_sqrt (p _),sq_sqrt (q _)] at u
  refine (pow_le_pow_left₀ (integral_nonneg fun _=>by positivity) u 2).trans_eq ?_
  rw [mul_pow,sq_sqrt (integral_nonneg p),sq_sqrt (integral_nonneg q)]

def soft (u:Mode→ℝ):=∫ k,u k^2/freq k ∂photon

theorem ann_slot {u:Mode→ℝ} {f:Wave} (a:Integrable (fun k=>u k^2/freq k) photon)
    {z:Config} (b:Integrable (fun k=>slotEnergy f (k,z)) photon):
    ‖ann u f z‖^2≤soft u*(∫ k,slotEnergy f (k,z) ∂photon):=by
  have c: (∫ k,‖(u k:ℂ)*f (k::z)‖ ∂photon)=
      ∫ k,√(u k^2/freq k)*√(slotEnergy f (k,z)) ∂photon:=by
    apply integral_congr_ae
    filter_upwards [freq_pos] with k p
    simp only [slotEnergy,push,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      sqrt_div (sq_nonneg _),sqrt_mul p.le,sqrt_sq_eq_abs,sqrt_sq (norm_nonneg _)]
    field_simp [(sqrt_pos.mpr p).ne']
  have w:=norm_integral_le_integral_norm (μ:=photon) (fun k=>(u k:ℂ)*f (k::z))
  rw [c] at w
  exact (pow_le_pow_left₀ (norm_nonneg _) w 2).trans
    (sqrt_product a b (fun _=>div_nonneg (sq_nonneg _) (freq_nn _)) (fun _=>slotEnergy_nn ..))

end UV.PauliFierz
