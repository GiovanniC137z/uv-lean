import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import UV.ChordFinishJets
/-! The real Wilson phase and the full spin polynomial have displacement
jets of all orders, uniformly in the initial point and unit direction. -/
noncomputable section
namespace UV.RelativeSoft.Chord
open Set Real MeasureTheory Filter UV.HeatLinkMarks UV.FurtherCurvatureShell UV.SectorPlane
open scoped ContDiff Topology RealInnerProductSpace Matrix.Norms.L2Operator
local notation "V" => OSFourSpace
variable {I : Type} [TopologicalSpace I] {u : I → V}
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem fieldPoly {b : NormalReciprocalBasis} {A : V → E}
    (ha : ContDiff ℝ ∞ A) (hp : ∀ (w : NormalReciprocalLattice b) x, A ((w:V)+x)=A x)
    {x : I → V} (cx : Continuous x) {t : I → ℝ} (ct : Continuous t) :
    Poly (fun i z => A (x i+t i • z)) := by
    obtain ⟨C,hC⟩ := (ZSpan.fundamentalDomain_isBounded b).isCompact_closure.exists_bound_of_continuousOn
      ha.continuous.continuousOn
    refine ⟨ha.continuous.comp (by fun_prop),max C 0,le_max_right ..,0,?_⟩
    intro i z
    let y := x i+t i • z
    have m := hC _ (subset_closure (ZSpan.fract_mem_fundamentalDomain b y))
    have e := hp (ZSpan.floor b y) (ZSpan.fract b y)
    rw [ZSpan.fract_apply,add_sub_cancel] at e
    rw [pow_zero,mul_one]
    change ‖A y‖ ≤ _
    rw [e]; exact m.trans (le_max_left ..)

theorem field (n : ℕ) {b : NormalReciprocalBasis} {A : V → E}
    (ha : ContDiff ℝ ∞ A) (hp : ∀ (w : NormalReciprocalLattice b) x, A ((w:V)+x)=A x)
    {x : I → V} (cx : Continuous x) {t : I → ℝ} (ct : Continuous t) (ht : ∀ i, ‖t i‖ ≤ 1)
    (cu : Continuous u) (hu : ∀ i, ‖u i‖ ≤ 1) :
    Jet u (fun i z => A (x i+t i • z)) n := by
  induction n generalizing E with
  | zero => exact fieldPoly ha hp cx ct
  | succ n ih =>
    have hd : ContDiff ℝ ∞ (fderiv ℝ A) := ha.fderiv_right (by simp)
    have pd (w : NormalReciprocalLattice b) (z : V) :
        fderiv ℝ A ((w:V)+z)=fderiv ℝ A z := by
      rw [←fderiv_comp_add_left]
      simp_rw [hp w]
    have der := ih hd pd
    have du := independent u n (ct.smul cu) zero_le_one (fun i => by
      rw [norm_smul]; exact mul_le_one₀ (ht i) (norm_nonneg _) (hu i))
    refine ⟨fieldPoly ha hp cx ct,fun i z => fderiv ℝ A (x i+t i • z) (t i • u i),?_,der.ap du⟩
    intro i z s
    exact (ha.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      (((velocity z (u i) s).const_smul (t i)).const_add (x i))

def avg (f : I × ℝ → V → ℝ) (i : I) (z : V) := ∫ t in (0:ℝ)..1, f (i,t) z

theorem avg_poly {f : I × ℝ → V → ℝ} (h : Poly f) : Poly (avg f) := by
  obtain ⟨hc,C,hC,p,hf⟩ := h
  refine ⟨?_,C,hC,p,fun i z => ?_⟩
  · unfold Function.uncurry avg
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact hc.comp (show Continuous (fun a : (I × V) × ℝ => ((a.1.1,a.2),a.1.2)) by fun_prop)
  · simpa [avg] using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
      (f := fun t => f (i,t) z) (fun t _ => hf (i,t) z)

theorem avg_jet {n : ℕ} {f : I × ℝ → V → ℝ} (hu : ∀ i, ‖u i‖ ≤ 1)
    (h : Jet (fun a : I × ℝ => u a.1) f n) : Jet u (avg f) n := by
  induction n generalizing f with
  | zero => exact avg_poly h
  | succ n ih =>
    obtain ⟨hf,g,d,hg⟩ := h
    refine ⟨avg_poly hf,avg g,?_,ih hg⟩
    intro i z s
    let F := fun (a t : ℝ) => f (i,t) (z+a • u i)
    let G := fun (a t : ℝ) => g (i,t) (z+a • u i)
    have cf a : Continuous (F a) := hf.1.comp
      (show Continuous (fun t : ℝ => ((i,t),z+a • u i)) by fun_prop)
    obtain ⟨hc,C,hC,p,hb⟩ := hg.poly
    have cg a : Continuous (G a) := hc.comp
      (show Continuous (fun t : ℝ => ((i,t),z+a • u i)) by fun_prop)
    let B := fun _ : ℝ => C*(1+(‖z‖+(‖s‖+1)))^p
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G) (bound:=B)
      (by norm_num : (0:ℝ)<1) (Eventually.of_forall fun a => (cf a).aestronglyMeasurable)
      ((cf s).intervalIntegrable ..) (cg s).aestronglyMeasurable (Eventually.of_forall fun t _ a ha => ?_)
      (continuous_const.intervalIntegrable ..) (Eventually.of_forall fun t _ a _ => d (i,t) z a)).2
    apply (hb (i,t) _).trans
    apply mul_le_mul_of_nonneg_left _ hC
    apply pow_le_pow_left₀ (by positivity)
    have hh : ‖a‖ ≤ ‖s‖+1 := by
      rw [Metric.mem_ball,dist_eq_norm] at ha
      linarith [norm_sub_norm_le a s]
    apply add_le_add_left
    apply (norm_add_le ..).trans
    rw [norm_smul]
    exact add_le_add_left ((mul_le_of_le_one_right (norm_nonneg _) (hu i)).trans hh) _

theorem phaseJet (n : ℕ) {b : NormalReciprocalBasis} {A : V → V}
    (ha : ContDiff ℝ ∞ A) (hp : LatticePeriodic b A) (e : ℝ)
    {x : I → V} (cx : Continuous x) (cu : Continuous u) (hu : ∀ i, ‖u i‖ ≤ 1) :
    Jet u (fun i z => chordPhase e A (x i) z) n := by
  let τ := fun a : I × ℝ => min (max a.2 0) 1
  have ht (a) : ‖τ a‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (le_max_right ..) zero_le_one)]
    exact min_le_right ..
  have h := field n ha hp (cx.comp (continuous_fst (Y:=ℝ))) (by unfold τ; fun_prop) ht
    (cu.comp continuous_fst) (fun a => hu a.1)
  have w := (disp n (cu.comp (continuous_fst (Y:=ℝ))) (fun a => hu a.1)).map (innerSL ℝ)
  have j := avg_jet hu (w.ap h)
  have eq i z :
      (∫ t in (0:ℝ)..1, ⟪z,A (x i+t • z)⟫) =
      avg (fun a v => ⟪v,A (x a.1+τ a • v)⟫) i z := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp [τ, max_eq_left ht.1,min_eq_left ht.2]
  simp_rw [chordPhase,eq]
  exact ((((j.map (ContinuousLinearMap.mul ℝ ℝ e)).map Complex.ofRealCLM).mul
    (fixed u n Complex.I)).cexp (by intros; simp))

end UV.RelativeSoft.Chord
