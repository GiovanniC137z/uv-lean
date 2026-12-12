import UV.LockedFeynman
import UV.EffectiveBlockSchwinger
import UV.EffectiveRadialEndpoints

/-! Absolute convergence and coefficient extraction in the effective
single-block model on the directly convergent channel domain. -/
noncomputable section
open UV.Carrier MeasureTheory Set Filter
open scoped Topology
namespace UV.SectorPlane.Effective

def gap (m : ℝ) (z : ℂ) (x : ℝ) : ℂ := (m:ℂ)^2-(x:ℂ)*(1-x)*z

def weight (a m : ℝ) (z : ℂ) (x u : ℝ) : ℂ :=
  ((u * effectiveRadialJ u a : ℝ):ℂ) * Complex.exp (-(u:ℂ)*gap m z x)

theorem same_radial (u a : ℝ) : effectiveRadialJ u a = radialEndpointIntegral u a := by
  unfold effectiveRadialJ radialEndpointIntegral
  simp_rw [show ∀ r : ℝ, -u*r^2-a*r = -(a*r)-u*r^2 by intro r; ring]

theorem radial_measurable (a : ℝ) : Measurable (fun u => effectiveRadialJ u a) := by
  have h : Measurable (fun p : ℝ × ℝ => p.2 ^ 3 * Real.exp (-p.1 * p.2 ^ 2 - a * p.2)) :=
    by fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable

def envelope (a d u : ℝ) := u * Real.exp (-u*d) * radialEndpointIntegral u a

theorem envelope_integrable {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    IntegrableOn (envelope a d) (Ioi 0) := by
  have hi := (effectiveBlockJoint_integrable ha hd).integral_prod_right
  simpa only [effectiveBlockJoint_outer_integral,envelope] using hi

theorem estimate {a m d x u : ℝ} {z : ℂ} (hd : d ≤ (gap m z x).re) (hu : 0 ≤ u) :
    ‖weight a m z x u‖ ≤ envelope a d u := by
  have hj : 0 ≤ effectiveRadialJ u a := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro r hr
    have : 0 < r := hr
    positivity
  rw [weight,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),Complex.norm_exp,
    Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.neg_im,Complex.ofReal_im,
    neg_zero,zero_mul,sub_zero,envelope,←same_radial,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hd (neg_nonpos.mpr hu))) hu) hj

theorem absolute {a m : ℝ} {z : ℂ} (ha : 0 < a)
    (hz : ∀ x ∈ Icc (0:ℝ) 1, 0 < (gap m z x).re) :
    (∀ x ∈ Icc (0:ℝ) 1, IntegrableOn (weight a m z x) (Ioi 0)) ∧
    Integrable (fun p : ℝ × ℝ => weight a m z p.1 p.2)
      ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioi 0))) := by
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    (show ContinuousOn (fun y => (gap m z y).re) (Icc 0 1) by unfold gap; fun_prop)
  have hj := radial_measurable a
  have hi := envelope_integrable ha (hz x hx)
  have hs : Measurable (fun p : ℝ × ℝ => weight a m z p.1 p.2) := by unfold weight gap; fun_prop
  constructor
  · intro y hy
    apply hi.mono' ((hs.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact estimate (hmin hy) (le_of_lt hu)
  · haveI : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    apply (hi.comp_snd (μ := volume.restrict (Ioc (0:ℝ) 1))).mono' hs.aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi),
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with p hp hq
    exact estimate (hmin (Ioc_subset_Icc_self hq)) (le_of_lt hp)

def block (a m : ℝ) (z : ℂ) :=
  ((8*Real.pi^2:ℝ)⁻¹:ℂ) *
    ∫ x in Ioc (0:ℝ) 1, ∫ u in Ioi (0:ℝ), weight a m z x u

theorem transport {E : Type*} [NormedAddCommGroup E] (diamond : Plane E) (ε : Evolution)
    (h : Height) {a m s : ℝ} (ha : 0 < a)
    (hz : ∀ x ∈ Icc (0:ℝ) 1, 0 < m^2-x*(1-x)*s) :
    let z := (s:ℂ)+Complex.I*((diamond.eta ε*(h:ℝ):ℝ):ℂ)
    let W := fun x u : ℝ => directed ((u * effectiveRadialJ u a : ℝ):ℂ) *
      liftFunction (fun v => Complex.exp (-(u:ℂ)*v)) (diamond.channel ε h m s x)
    Integrable (fun p : ℝ × ℝ => W p.1 p.2)
      ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioi 0))) ∧
    directed ((8*Real.pi^2:ℝ)⁻¹:ℂ) *
      (∫ x in Ioc (0:ℝ) 1, ∫ u in Ioi (0:ℝ), W x u) = directed (block a m z) := by
  intro z W
  have hgap : ∀ x ∈ Icc (0:ℝ) 1, 0 < (gap m z x).re := by
    intro x hx
    simpa [gap,z,pow_two] using hz x hx
  obtain ⟨hi,hj⟩ := absolute ha hgap
  have he : W = fun x u => directed (weight a m z x u) := by
    funext x u
    unfold W weight
    rw [directed_mul]
    simp [gap,z,liftFunction,Plane.channel,Plane.poleDenominator,directed]
  rw [he]
  refine ⟨directed_integrable hj,?_⟩
  rw [block,directed_mul,←directed_integral hj.integral_prod_left]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact directed_integral (hi x (Ioc_subset_Icc_self hx))

end UV.SectorPlane.Effective
