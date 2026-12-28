import UV.OpticalEndpointSample

/-! Pass from clipped, separated slices to a single exponential on the whole path with both endpoint observables. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipPair
open private UV.OpticalPairVolume.path_occupation_measurable from UV.NeutralTipCellCoulombForm
variable {T K : ℝ} (P : Cost)

def volumeTerm (V g f : ℝ→ℝ) (p : RadialHistory T) :=
  ENNReal.ofReal (g (p.val 0) * exp (neutralRadialOccupation V p) * f (p.val T))

theorem volumeTerm_meas (ht : 0<T) {V g f : ℝ→ℝ}
    (m : Measurable V) (mg : Measurable g) (mf : Measurable f) :
    Measurable (@volumeTerm T V g f) :=
  (((mg.comp (observe 0)).mul (UV.OpticalPairVolume.path_occupation_measurable ht.le m).exp).mul
    (mf.comp (observe T))).ennreal_ofReal

theorem fatou_cap {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : Ω→ℝ≥0∞} {g : ℕ→Ω→ℝ≥0∞} {C : ℝ≥0∞}
    (m : ∀ n,Measurable (g n)) (h : ∀ p,Tendsto (fun n=>g n p) atTop (𝓝 (f p)))
    (b : ∀ᶠ n in atTop,(∫⁻ p,g n p ∂μ)≤C) : (∫⁻ p,f p ∂μ) ≤ C := by
  calc
    _ = ∫⁻ p,liminf (fun n=>g n p) atTop ∂μ := lintegral_congr fun p=>(h p).liminf_eq.symm
    _ ≤ _ := lintegral_liminf_le m
    _ ≤ liminf (fun _ : ℕ=>C) atTop := liminf_le_liminf b
    _ = C := tendsto_const_nhds.liminf_eq

theorem clipped_path (ht : 0<T) (hK : 0≤K) (cut : 4*exp 1*(∫ r,tail P K r ∂radialMeasure) ≤ 1)
    (N : ℕ) (G F : Test) :
    (∫⁻ p,volumeTerm (clipped P N) G.f F.f p ∂neutralContinuousRadialLaw ht) ≤
      ENNReal.ofReal (‖vec G‖*(exp (T*rate K)*‖vec F‖)) := by
  apply fatou_cap _ (approx_meas P N G F)
  · intro p
    have c : ContinuousOn (fun v=>clipped P N (p.val v)) (Icc (0:ℝ) T) :=
      (P.cont.comp p.val.continuous.continuousOn p.property).inf continuousOn_const
    have h := Real.continuous_exp.continuousAt.tendsto.comp (quad_limit ht c)
    have a := (h.const_mul (G.f (p.val 0))).mul_const (F.f (p.val T))
    exact ENNReal.tendsto_ofReal a
  have e := ((tick_zero T).const_mul 2).mul_const (N:ℝ)
  rw [mul_zero,zero_mul] at e
  filter_upwards [e.eventually_lt_const zero_lt_one] with n hn
  rw [sample_grid P ht]
  have j := paid_grid P hK cut (tick_pos ht n) hn.le G F (2^n)
  have d : ((2^n:ℕ):ℝ)*tick T n=T := by
    unfold tick
    push_cast
    field_simp
  rw [d] at j
  exact j

theorem uncapped (ht : 0<T) (p : RadialHistory T) :
    ∀ᶠ N : ℕ in atTop,neutralRadialOccupation (clipped P N) p=neutralRadialOccupation P.V p := by
  have c : ContinuousOn (fun v=>P.V (p.val v)) (Icc (0:ℝ) T) :=
    P.cont.comp p.val.continuous.continuousOn p.property
  obtain ⟨B,b⟩ := isCompact_Icc.exists_bound_of_continuousOn c
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)] with N hN
  unfold neutralRadialOccupation
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le ht.le] at hx
  exact min_eq_left ((le_abs_self _).trans ((b _ hx).trans hN))

end UV.OpticalMoment
