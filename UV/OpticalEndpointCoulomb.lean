import UV.OpticalEndpointModel

/-! The time connection is integrated at its actual moving readout depth. Square each endpoint in its own carrier frequency before summing the full spatial Coulomb kernel. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open private UV.MovingChargedDepth.scalar_end_square from UV.MovingIntervalFourier
namespace Model

variable {cal : Bool} (M : Model cal)

def primitive (p : M.Path) (t : ℝ) (z : Photon) :=
  scalarEnd (M.aperture p) 0 t z.2 (M.momentum z.1)

def coulomb (p : M.Path) (t : ℝ) (z : Photon) :=
  if z.1=0 then 0 else ‖M.primitive p t z‖/‖M.momentum z.1‖

def row (p : M.Path) (k : Site) (s : ℝ) :=
  if k=0 then (0:ℝ≥0∞) else
    ENNReal.ofReal (exp (-(2*M.aperture p s*‖M.momentum k‖))/‖M.momentum k‖^2)

theorem coulomb_nn (p : M.Path) (t : ℝ) (z : Photon) : 0≤M.coulomb p t z := by
  unfold coulomb
  split <;> positivity

theorem row_m (p : M.Path) (k : Site) : Measurable (M.row p k) := by
  unfold row
  by_cases h : k=0
  · simp only [if_pos h]
    exact measurable_const
  · simp only [if_neg h]
    exact ((((measurable_const.mul (M.aperture_m p)).mul_const _).neg.exp).div_const _).ennreal_ofReal

theorem primitive_square (p : M.Path) {t : ℝ} (ht : t∈Icc (0:ℝ) M.T) (k : Site) :
    (∫⁻ ν : ℝ, ENNReal.ofReal (M.coulomb p t (k,ν)^2)) ≤
      ENNReal.ofReal (2*π) * ∫⁻ s,M.row p k s ∂M.slab := by
  by_cases h : k=0
  · simp [coulomb,row,h]
  let a:=‖M.momentum k‖
  let f (s : ℝ):=exp (-(2*M.aperture p s*a))/a^2
  have i : IntegrableOn f (Ioc 0 t) := by
    have m : Measurable f :=
      (((measurable_const.mul (M.aperture_m p)).mul_const _).neg.exp).div_const _
    apply Integrable.of_bound m.aestronglyMeasurable (1/a^2)
    filter_upwards with s
    dsimp only [f]
    rw [Real.norm_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg
      (mul_nonneg (by norm_num) (M.width_nn _)) (norm_nonneg _)))
  obtain ⟨u,e⟩:=UV.MovingChargedDepth.scalar_end_square (M.aperture p) (M.aperture_m p)
    (fun _=>M.width_nn _) 0 t (M.momentum k)
  simp only [coulomb,h,if_false,div_pow,primitive]
  rw [←ofReal_integral_eq_lintegral_ofReal (u.div_const (a^2))
    (ae_of_all _ fun _=>div_nonneg (sq_nonneg _) (sq_nonneg _)),integral_div,e,uIoc_of_le ht.1,
    mul_div_assoc,ENNReal.ofReal_mul (p:=2*π) (by positivity)]
  apply mul_le_mul' le_rfl
  have eq : (∫ s in Ioc 0 t,exp (-2*M.aperture p s*‖M.momentum k‖))/a^2 = ∫ s in Ioc 0 t,f s := by
    unfold f a
    simp_rw [neg_mul,integral_div]
  rw [eq,ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun s=>by unfold f;positivity)]
  refine le_trans (b:=∫⁻ s, ENNReal.ofReal (f s) ∂M.slab)
    (lintegral_mono_set (Ioc_subset_Ioc_right ht.2)) ?_
  exact le_of_eq (lintegral_congr fun s=>by simp only [row,if_neg h]; rfl)

def AC := 26/M.d^2/(2*M.d)*M.a⁻¹

theorem AC_pos : 0<M.AC := by
  have d:=M.hd
  have a:=M.ha
  unfold AC
  positivity

theorem row_sum (p : M.Path) {s : ℝ} (hs : s∈Ioc (0:ℝ) M.T) :
    (∑' k,M.row p k s)≤ENNReal.ofReal M.AC*ENNReal.ofReal (M.demand p s) := by
  have r:=p.property s (Ioc_subset_Icc_self hs)
  have h:=M.width_pos r
  have d:=M.hd
  refine (ordered_torus_spatial_chord_budgets M.hd M.gap h).2.trans ?_
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul M.AC_pos.le]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = 26/M.d^2/(2*M.d)*(M.width (p.val s))⁻¹ := by field_simp
    _ ≤ 26/M.d^2/(2*M.d)*(M.a⁻¹*M.E.rate (p.val s)) :=
      mul_le_mul_of_nonneg_left (M.inverse_width r) (by positivity)
    _ = _ := by rw [AC,demand,mul_assoc]

theorem temporal (p : M.Path) {t : ℝ} (ht : t∈Icc (0:ℝ) M.T) :
    (∫⁻ z,ENNReal.ofReal (M.coulomb p t z ^2) ∂photonLaw) ≤
      ENNReal.ofReal (2*π*M.AC*M.B p) := by
  refine (lintegral_prod_le _).trans ?_
  rw [lintegral_count]
  refine (ENNReal.tsum_le_tsum (M.primitive_square p ht)).trans ?_
  rw [ENNReal.tsum_mul_left,←lintegral_tsum (fun k=>(M.row_m p k).aemeasurable),
    ENNReal.ofReal_mul (mul_nonneg (by positivity) M.AC_pos.le),
    ENNReal.ofReal_mul (q:=M.AC) (by positivity),mul_assoc,←M.demand_total,
    ←lintegral_const_mul _ (M.demand_m p).ennreal_ofReal]
  exact mul_le_mul' le_rfl (lintegral_mono_ae
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs=>M.row_sum p hs))

end Model

end UV.OpticalMoment
