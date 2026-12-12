import UV.CTFinishLog

/-! Differentiation of the relative logarithm under the hopping
integral. The compact tube and the derivative majorant are obtained
from the gap, without assumptions on derivatives of the determinant. -/

noncomputable section
open MeasureTheory Matrix Set Filter
open scoped Matrix.Norms.L2Operator ContDiff Topology

namespace UV.SectorPlane

variable {P ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
variable {D T : P → Matrix ι ι ℂ}

theorem ct_pencil_smooth (hD : ContDiff ℝ ∞ D) (hT : ContDiff ℝ ∞ T) (t : ℝ) :
    ContDiff ℝ ∞ (ctPencil D T t) := hD.add (hT.const_smul (t:ℂ))

theorem CTVariation.pencil_continuousAt (w : CTVariation P)
    (hD : ContDiff ℝ ∞ D) (hT : ContDiff ℝ ∞ T) {z : P × ℝ}
    (hu : IsUnit (ctPencil D T z.2 z.1)) :
    ContinuousAt (fun q : P × ℝ => w.eval (ctPencil D T q.2) T q.1) z := by
  have hc (vs : List P) :
      Continuous (fun q : P × ℝ => ctJet vs (ctPencil D T q.2) q.1) := by
    unfold ctPencil
    simp only [fun t : ℝ => ctJet_add hD (hT.const_smul (t:ℂ)),ctJet_factor]
    exact ((ctJet_smooth hD vs).continuous.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).smul ((ctJet_smooth hT vs).continuous.comp continuous_fst))
  have hp : Continuous (fun q : P × ℝ => ctPencil D T q.2 q.1) := hc []
  have hi : ContinuousAt (fun q : P × ℝ => (ctPencil D T q.2 q.1)⁻¹) z := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact (differentiableAt_inverse (𝕜 := ℝ) hu).continuousAt.comp (f := fun q : P × ℝ => ctPencil D T q.2 q.1) hp.continuousAt
  induction w with
  | root vs => exact hi.mul (((ctJet_smooth hT vs).continuous.comp continuous_fst).continuousAt)
  | insert v vs a ha => exact (hi.mul (hc (v::vs)).continuousAt).mul ha
  | add a b ha hb => exact ha.add hb
  | neg a ha => exact ha.neg

def ctInterpolate (D T : P → Mat) (L : Mat →L[ℝ] ℂ) (w : CTVariation P) (x : P) :=
  ∫ t in Icc (0:ℝ) 1, L (w.eval (ctPencil D T t) T x)

set_option maxHeartbeats 500000 in
theorem ct_interpolate_derivative (hD : ContDiff ℝ ∞ D) (hT : ContDiff ℝ ∞ T)
    (L : Mat →L[ℝ] ℂ) (w : CTVariation P) {x : P}
    (hu : ∀ t ∈ Icc (0:ℝ) 1, IsUnit (ctPencil D T t x)) (v : P) :
    HasDerivAt (fun u : ℝ => ctInterpolate D T L w (x+u • v))
      (ctInterpolate D T L (w.diff v) x) 0 := by
  let X := fun u : ℝ => x+u • v
  let F := fun (W : CTVariation P) (u t : ℝ) => L (W.eval (ctPencil D T t) T (X u))
  have hX : Continuous X := by unfold X; fun_prop
  have hX0 : X 0 = x := by simp [X]
  have hnb : ∀ᶠ u in 𝓝 (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, IsUnit (ctPencil D T t (X u)) :=
    (hX.tendsto 0).eventually (ct_gapped_neighborhood hD.continuous hT.continuous (by rw [hX0]; exact hu))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hnb
  let I := Icc (0:ℝ) 1
  let J := Metric.closedBall (0:ℝ) (δ/2)
  have hgap (u) (hu : u ∈ J) (t) (ht : t ∈ I) : IsUnit (ctPencil D T t (X u)) :=
    hball (Metric.closedBall_subset_ball (half_lt_self hδ) hu) t ht
  have hc (W : CTVariation P) : ContinuousOn (fun p : ℝ × ℝ => F W p.1 p.2) (J ×ˢ I) := by
    intro p hp
    have he := W.pencil_continuousAt hD hT (z := (X p.1,p.2)) (hgap _ hp.1 _ hp.2)
    exact (L.continuous.continuousAt.comp
      (he.comp (f := fun q : ℝ × ℝ => (X q.1,q.2)) ((hX.comp continuous_fst).prodMk continuous_snd).continuousAt)).continuousWithinAt
  have hi (W : CTVariation P) (u) (hu : u ∈ J) :
      Integrable (F W u) (volume.restrict I) := by
    have h : ContinuousOn (F W u) I :=
      (hc W).comp (f := fun t : ℝ => (u,t)) ((continuous_const (y := u)).prodMk continuous_id).continuousOn (fun t ht => ⟨hu,ht⟩)
    exact h.integrableOn_compact isCompact_Icc
  have hz : (0:ℝ) ∈ J := Metric.mem_closedBall_self (half_pos hδ).le
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (0:ℝ) (δ/2)).prod isCompact_Icc).exists_bound_of_continuousOn
    (hc (w.diff v))
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict I)
    (F := F w) (F' := F (w.diff v)) (x₀ := (0:ℝ)) (bound := fun _ => M) (half_pos hδ)
    (by
      filter_upwards [Metric.closedBall_mem_nhds (0:ℝ) (half_pos hδ)] with u hu
      exact (hi w u hu).aestronglyMeasurable)
    (hi w 0 hz) (hi (w.diff v) 0 hz).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact fun u h => hM (u,t) ⟨Metric.ball_subset_closedBall h,ht⟩)
    (integrable_const _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      intro u hu
      have hd := w.derivative (ct_pencil_smooth hD hT t) hT (hgap u (Metric.ball_subset_closedBall hu) t ht) v
      have h := L.hasFDerivAt.comp_hasDerivAt 0 hd
      have hline : HasDerivAt (fun a : ℝ => a-u) 1 u := (hasDerivAt_id u).sub_const u
      have hs : (fun a : ℝ => F w a t) =
          (L ∘ (fun s : ℝ => w.eval (ctPencil D T t) T (X u + s • v))) ∘ (fun a => a-u) := by
        funext a
        simp only [F,X,Function.comp_def,sub_smul]
        congr 2
        abel
      rw [hs]
      simpa only [F,one_smul] using
        h.scomp_of_eq u hline (sub_self u).symm)
  simpa only [F,hX0,ctInterpolate,I] using hh.2

theorem ct_interpolate_jets (hD : ContDiff ℝ ∞ D) (hT : ContDiff ℝ ∞ T)
    (L : Mat →L[ℝ] ℂ) (us : List P) {x : P}
    (hu : ∀ t ∈ Icc (0:ℝ) 1, IsUnit (ctPencil D T t x)) :
    ctJet us (ctInterpolate D T L (.root [])) x = ctInterpolate D T L (.mixed us) x := by
  induction us generalizing x with
  | nil => rfl
  | cons v vs ih =>
    have ht : Tendsto (fun u : ℝ => x + u • v) (𝓝 0) (𝓝 x) := by
      have hc : Continuous (fun u : ℝ => x + u • v) := by fun_prop
      simpa only [zero_smul,add_zero] using hc.tendsto 0
    have he := ht.eventually (ct_gapped_neighborhood hD.continuous hT.continuous hu)
    have hd := ct_interpolate_derivative hD hT L (.mixed vs) hu v
    exact (hd.congr_of_eventuallyEq (he.mono fun _ h => ih h)).deriv

theorem ct_log_mixed (hD : ContDiff ℝ ∞ D) (hT : ContDiff ℝ ∞ T) (us : List P) {x : P}
    (hu : ∀ t ∈ Icc (0:ℝ) 1, IsUnit (ctPencil D T t x)) :
    ctJet us (ctLog D T) x =
      ∫ t in Icc (0:ℝ) 1, ((CTVariation.mixed us).eval (ctPencil D T t) T x).trace := by
  let L := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap
  have he : ctLog D T = ctInterpolate D T L (.root []) := by
    funext y
    simp only [ctLog,ctJacobi_trace]
    rfl
  rw [he,ct_interpolate_jets hD hT L us hu]
  rfl

end UV.SectorPlane
