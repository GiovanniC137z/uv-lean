import UV.CTPhotonEdge
import UV.CTPacketHard

/-! Continuity away from the omitted spatial mode, including at zero geometric-time momentum. The longitudinal quotient is identically zero in a neighborhood of the origin. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open Real CTPhoton UV.SectorPlane.CTPacketGraph
open scoped RealInnerProductSpace

variable {v : ℝ} (g : GradedGaugeCutoff v) (hv : 0<v)

theorem projector_cont (i j : Fin 3) {p : Spatial} (hp : p≠0) :
    ContinuousAt (orderedSpatialProjector i j) p := by
  change ContinuousAt (fun x => orderedSpatialProjector i j x) p
  simp only [orderedSpatialProjector,Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_singleton]
  fun_prop (disch := first | exact hp | positivity | simp [hp])

include hv

theorem divided_cont : Continuous (fun t => g.theta t/t) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t=0
  · subst t
    apply (continuousAt_const (y:=(0:ℝ))).congr
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hv] with x hx
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hx
    simp [g.low x hx.le]
  exact g.smooth.continuous.continuousAt.div continuousAt_id ht

theorem scalar_cont (e : GradedScalarEnd) (s : Bool) :
    Continuous (fun z : ℝ × ℝ => scalar g e s z.1 z.2) := by
  have hc := (divided_cont g hv).comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
  have ht := g.smooth.continuous.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
  cases e <;> cases s <;> simp only [scalar,if_true,if_false,Bool.false_eq_true,
    GradedScalarEnd.factor,RootedScalarEnd.factor] <;>
    first | exact continuous_const | exact continuous_snd.mul hc | exact hc |
      exact continuous_const.sub ht |
      exact (continuous_const.min continuous_snd).mul (continuous_const.sub ht)

theorem endpoint_cont (e : Option GradedScalarEnd) (s : Bool) {t : V → ℝ}
    (ht : Continuous t) {q : V} (hq : (orderedPhotonChart q).2≠0) :
    ContinuousAt (fun p => endpoint g e s (t p) ‖(orderedPhotonChart p).2‖) q := by
  have hp := spatial_continuous.norm
  have hu : Continuous (fun x => √(t x^2 + ‖(orderedPhotonChart x).2‖^2)) :=
    ((ht.pow 2).add (hp.pow 2)).sqrt
  have hn : √(t q^2 + ‖(orderedPhotonChart q).2‖^2) ≠ 0 :=
    (sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero
      (norm_ne_zero_iff.mpr hq)))).ne'
  cases e with
  | none =>
    cases s
    · exact (continuous_const.min hu).continuousAt.div hu.continuousAt hn
    · exact hu.continuousAt.inv₀ hn
  | some j =>
    exact ((scalar_cont g hv j s).comp (ht.prodMk hp)).continuousAt.div hp.continuousAt
      (norm_ne_zero_iff.mpr hq)

def uncutValue (e : CTPhoton) (g : GradedGaugeCutoff v) (a : ℝ) (s d : Bool) (q : OSFourSpace) :=
  let y := orderedPhotonChart q
  let p := ‖y.2‖
    match e with
    | .transverse i j => orderedSpatialProjector i j y.2 *
        (exp (-(2*a*p)) * (endpoint g none s y.1 p * endpoint g none d (-y.1) p))
    | .coulomb l r => exp (-(2*a*p)) * (endpoint g (some l) s y.1 p * endpoint g (some r) d (-y.1) p)

theorem value_cont (e : CTPhoton) (s d : Bool) (a : ℝ)
    {q : V} (hq : (orderedPhotonChart q).2≠0) :
    ContinuousAt (e.value g a s d) q := by
  have ht : Continuous (fun p => (orderedPhotonChart p).1) := by
    simp only [ordered_photon_chart_time]
    exact (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).continuous
  have hp := spatial_continuous.norm
  have he : Continuous (fun p => exp (-(2*a*‖(orderedPhotonChart p).2‖))) :=
    Real.continuous_exp.comp (continuous_const.mul hp).neg
  have h0 := norm_ne_zero_iff.mpr hq
  have hq' : uncutValue e g a s d =ᶠ[𝓝 q] e.value g a s d := by
    filter_upwards [hp.continuousAt.eventually_ne h0] with p h
    cases e <;> simp only [CTPhoton.value,if_neg h,uncutValue]
  refine ContinuousAt.congr ?_ hq'
  cases e with
  | transverse i j =>
    have hpr : ContinuousAt (fun x => orderedSpatialProjector i j (orderedPhotonChart x).2) q :=
      (projector_cont i j hq).tendsto.comp (spatial_continuous.tendsto q)
    exact hpr.mul
      (he.continuousAt.mul ((endpoint_cont g hv none s ht hq).mul
        (endpoint_cont g hv none d ht.neg hq)))
  | coulomb i j =>
    exact he.continuousAt.mul ((endpoint_cont g hv (some i) s ht hq).mul
      (endpoint_cont g hv (some j) d ht.neg hq))

end UV.BoxLimit