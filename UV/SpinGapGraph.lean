import UV.SpinGapOrder
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Form completion for a smooth nonnegative interior potential.
The graph coordinates are (u,u',√V u). Their product norm is the
form norm with a unit scalar added. -/

noncomputable section
open Real Set Filter MeasureTheory
open UV.CollarEigenmode UV.ExpandedRadialOperator
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped ContDiff Topology

namespace UV.SpinGap
open scoped InnerProductSpace

abbrev Pair := WithLp 2 (RealRadialL2 × RealRadialL2)
abbrev State := WithLp 2 (RealRadialL2 × Pair)

structure Potential where
  V : ℝ → ℝ
  smooth : ContDiffOn ℝ ∞ V (Ioo 0 1)
  pos : ∀ r ∈ Ioo (0:ℝ) 1, 0 < V r

namespace Potential

variable (p : Potential)

theorem test_weight_cont (u : radialTests) :
    Continuous (fun r => u.val r * sqrt (p.V r)) :=
  (cutoff_mul_smooth u.property.1 u.property.2
    (p.smooth.sqrt (fun x h => (p.pos x h).ne'))).continuous

def derivPart (u : radialTests) := regularRadial (deriv u.val)
  (u.property.1.continuous_deriv (by simp))

def weightPart (u : radialTests) := regularRadial _ (p.test_weight_cont u)

def lift (u : radialTests) : State := WithLp.toLp 2
  (radialTestEmbedding u,WithLp.toLp 2 (derivPart u,p.weightPart u))

theorem lift_add (u v : radialTests) : p.lift (u+v) = p.lift u + p.lift v := by
  have hu := u.property.1.differentiable (by simp)
  have hv := v.property.1.differentiable (by simp)
  apply (WithLp.equiv 2 _).injective; apply Prod.ext
  · exact map_add radialTestEmbedding u v
  apply (WithLp.equiv 2 _).injective; apply Prod.ext
  · change derivPart (u+v) = derivPart u + derivPart v
    apply Lp.ext
    filter_upwards [regularRadial_coe _ ((u+v).property.1.continuous_deriv (by simp)),
      regularRadial_coe _ (u.property.1.continuous_deriv (by simp)),
      regularRadial_coe _ (v.property.1.continuous_deriv (by simp)),
      Lp.coeFn_add (derivPart u) (derivPart v)] with r h₁ h₂ h₃ h₄
    exact h₁.trans (((hu r).hasDerivAt.add (hv r).hasDerivAt).deriv.trans
      ((congrArg₂ (· + ·) h₂ h₃).symm.trans h₄.symm))
  · change p.weightPart (u+v) = p.weightPart u + p.weightPart v
    apply Lp.ext
    filter_upwards [regularRadial_coe _ (p.test_weight_cont (u+v)),
      regularRadial_coe _ (p.test_weight_cont u),regularRadial_coe _ (p.test_weight_cont v),
      Lp.coeFn_add (p.weightPart u) (p.weightPart v)] with r h₁ h₂ h₃ h₄
    exact h₁.trans ((add_mul _ _ _).trans ((congrArg₂ (· + ·) h₂ h₃).symm.trans h₄.symm))

theorem lift_smul (a : ℝ) (u : radialTests) : p.lift (a • u) = a • p.lift u := by
  have hu := u.property.1.differentiable (by simp)
  apply (WithLp.equiv 2 _).injective; apply Prod.ext
  · exact map_smul radialTestEmbedding a u
  apply (WithLp.equiv 2 _).injective; apply Prod.ext
  · change derivPart (a • u) = a • derivPart u
    apply Lp.ext
    filter_upwards [regularRadial_coe _ ((a • u).property.1.continuous_deriv (by simp)),
      regularRadial_coe _ (u.property.1.continuous_deriv (by simp)),
      Lp.coeFn_smul a (derivPart u)] with r h₁ h₂ h₃
    exact h₁.trans (((hu r).hasDerivAt.const_mul a).deriv.trans
      ((congrArg (a * ·) h₂).symm.trans h₃.symm))
  · change p.weightPart (a • u) = a • p.weightPart u
    apply Lp.ext
    filter_upwards [regularRadial_coe _ (p.test_weight_cont (a • u)),
      regularRadial_coe _ (p.test_weight_cont u),
      Lp.coeFn_smul a (p.weightPart u)] with r h₁ h₂ h₃
    exact h₁.trans ((mul_assoc _ _ _).trans ((congrArg (a * ·) h₂).symm.trans h₃.symm))

def graph : Submodule ℝ State :=
  (LinearMap.range (show radialTests →ₗ[ℝ] State from
    ⟨⟨p.lift,p.lift_add⟩,p.lift_smul⟩)).topologicalClosure

instance graphComplete : CompleteSpace p.graph :=
  (show IsClosed (p.graph : Set State) from isClosed_closure).completeSpace_coe

theorem lift_mem (u : radialTests) : p.lift u ∈ p.graph :=
  subset_closure (show p.lift u ∈ range p.lift from ⟨u,rfl⟩)

theorem approx {x : State} (hx : x ∈ p.graph) :
    ∃ u : ℕ → radialTests, Tendsto (fun n => p.lift (u n)) atTop (𝓝 x) := by
  obtain ⟨v,hv,h⟩ := mem_closure_iff_seq_limit.mp
    (show x ∈ closure (range p.lift) from hx)
  choose u hu using hv
  exact ⟨u,h.congr (fun n => (hu n).symm)⟩


theorem real_norm (u : RealRadialL2) (g : ℝ → ℝ)
    (h : ∀ᵐ r ∂radialMeasure, u r = g r) :
    ‖u‖^2 = ∫ r, g r^2 ∂radialMeasure := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (h.mono fun r hr => by simp [hr,sq])

def objective (t : ℝ) (f : RealRadialL2) (x : State) :=
  ‖x.fst - f‖^2 + t*‖x.snd‖^2

theorem objective_lift (t : ℝ) (f : ℝ → ℝ) (hf : Continuous f) (u : radialTests) :
    objective t (regularRadial f hf) (p.lift u) = action p.V t f u := by
  unfold objective
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖radialTestEmbedding u - regularRadial f hf‖^2 + t*(‖derivPart u‖^2 +
    ‖p.weightPart u‖^2) = _
  have hA : ∀ᵐ r ∂radialMeasure, (radialTestEmbedding u - regularRadial f hf) r =
      u.val r-f r := by
    filter_upwards [Lp.coeFn_sub (radialTestEmbedding u) (regularRadial f hf),
      radialTestEmbedding_coe u,regularRadial_coe f hf] with r h₁ h₂ h₃
    rw [h₁,Pi.sub_apply,h₂,h₃]
  have hi (v : ℝ → ℝ) (h : Continuous v) : Integrable (fun r => v r^2) radialMeasure :=
    (h.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hi₁ := hi _ (u.property.1.continuous.sub hf)
  have hi₂ := hi _ (u.property.1.continuous_deriv (by simp))
  have hi₃ := hi _ (p.test_weight_cont u)
  rw [real_norm _ (fun r => u.val r-f r) hA,
    real_norm (derivPart u) _ (regularRadial_coe _ _),
    real_norm (p.weightPart u) _ (regularRadial_coe _ _)]
  erw [← integral_add hi₂ hi₃,← integral_const_mul,
    ← integral_add hi₁ ((hi₂.add hi₃).const_mul t)]
  apply integral_congr_ae
  rw [radial_measure_eq_open]
  filter_upwards [ae_restrict_mem (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with r hr
  simp only [Pi.add_apply,cost,mul_pow,sq_sqrt (p.pos r hr).le]
  ring

theorem evaluation_bound (u : radialTests) {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) :
    (u.val r)^2 ≤ ‖p.lift u‖^2 := by
  have hu := u.property.1.continuous
  have hd := u.property.1.continuous_deriv (by simp)
  have h₀ : u.val 0 = 0 := image_eq_zero_of_notMem_tsupport
    (fun ht => lt_irrefl _ (u.property.2 ht).1)
  let g := fun x => 2 * (u.val x) * deriv u.val x
  have hc : Continuous g := (continuous_const.mul hu).mul hd
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=r)
    (f:=fun x => u.val x ^ 2) (f':=g)
    (fun x _ => by simpa [g] using ((u.property.1.differentiable (by simp) x).hasDerivAt.pow 2))
    (hc.intervalIntegrable ..)
  simp only [intervalIntegral.integral_of_le hr.1.le,h₀,zero_pow (by decide : 2 ≠ 0),sub_zero] at h
  rw [←h,WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  change _ ≤ ‖radialTestEmbedding u‖^2 + (‖derivPart u‖^2 + ‖p.weightPart u‖^2)
  rw [←add_assoc,real_norm _ _ (radialTestEmbedding_coe u),
    real_norm (derivPart u) _ (regularRadial_coe _ _)]
  apply le_add_of_le_of_nonneg _ (sq_nonneg _)
  have hi := ((hu.pow 2).add (hd.pow 2)).integrableOn_Icc (μ:=volume) (a:=0) (b:=1)
  rw [← integral_add ((hu.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((hd.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
  have hi' := hi.mono_set Ioc_subset_Icc_self
  apply le_trans _ (setIntegral_mono_set hi' (Eventually.of_forall fun x =>
    add_nonneg (sq_nonneg _) (sq_nonneg _)) (Eventually.of_forall (Ioc_subset_Ioc_right hr.2)))
  apply integral_mono (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (hi'.mono_set (Ioc_subset_Ioc_right hr.2))
  intro x
  unfold g
  nlinarith [sq_nonneg (u.val x-deriv u.val x)]

end Potential
end UV.SpinGap
