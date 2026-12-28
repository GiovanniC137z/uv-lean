import UV.OpticalEndpointMoment

/-! Bilinear estimate for arbitrary square-integrable endpoint ratios. Both endpoint functions and the full potential are uncapped in one Fatou step. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipPair
open private UV.OpticalPairVolume.path_occupation_measurable from UV.NeutralTipCellCoulombForm
variable {T : ℝ} (P : Cost)

structure Boundary where
  f : ℝ→ℝ
  m : Measurable f
  nn : ∀ r,0≤f r
  sq : Integrable (fun r=>f r ^2) law

def size (G : Boundary) := sqrt (∫ r,G.f r ^2 ∂law)
def capTest (G : Boundary) (N : ℕ) : Test where
  f r := min (G.f r) (N:ℝ)
  m := G.m.min measurable_const
  nn r := le_min (G.nn _) (by positivity)
  bound := ⟨N,fun r => min_le_right _ _⟩

theorem capped_norm (G : Boundary) (N : ℕ) : ‖vec (capTest G N)‖ ≤ size G := by
  apply le_sqrt_of_sq_le
  rw [vec_sq]
  exact integral_mono_of_nonneg (.of_forall fun _=>sq_nonneg _) G.sq
    (.of_forall fun r=>pow_le_pow_left₀ ((capTest G N).nn r) (min_le_left _ _) _)

theorem all_endpoints (ht : 0<T) :
    ∃ C>0,∀ G F : Boundary,
      (∫⁻ p,volumeTerm P.V G.f F.f p ∂neutralContinuousRadialLaw ht) ≤
        ENNReal.ofReal (size G*(C*size F)) := by
  obtain ⟨K,hK,k⟩ := cut_tail P
  refine ⟨exp (T*rate K),exp_pos _,fun G F=>?_⟩
  let f (N : ℕ) := @volumeTerm T (clipped P N) (capTest G N).f (capTest F N).f
  have m (N) : Measurable (f N) :=
    volumeTerm_meas ht (clip_m P N) (capTest G N).m (capTest F N).m
  apply fatou_cap _ m
  · intro p
    apply tendsto_const_nhds.congr'
    filter_upwards [uncapped P ht p,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (G.f (p.val 0))),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (F.f (p.val T)))] with N u g a
    simp only [f,volumeTerm,capTest,min_eq_left g,min_eq_left a,u]
  exact .of_forall fun N => (clipped_path P ht hK k N _ _).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul (capped_norm G N)
      (mul_le_mul_of_nonneg_left (capped_norm F N) (exp_nonneg _))
      (by positivity) (Real.sqrt_nonneg _)))

theorem boundary_finite (ht : 0<T) (G F : Boundary) :
    Integrable (fun p : RadialHistory T=>G.f (p.val 0) * exp (neutralRadialOccupation P.V p) *
      F.f (p.val T)) (neutralContinuousRadialLaw ht) := by
  obtain ⟨_,_,h⟩ := all_endpoints P ht
  have m := ((G.m.comp (observe 0)).mul
    (UV.OpticalPairVolume.path_occupation_measurable ht.le P.measurable).exp).mul (F.m.comp (observe T))
  refine ⟨m.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp_rw [←ofReal_norm_eq_enorm,Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg (G.nn _) (exp_nonneg _)) (F.nn _))]
  exact (h G F).trans_lt ENNReal.ofReal_lt_top

end UV.OpticalMoment
