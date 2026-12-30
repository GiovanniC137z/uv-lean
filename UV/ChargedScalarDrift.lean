import UV.ChargedDiagonalSharp

/-! A scalar supersolution with bounded residual evolves by at most
linear drift. The proof takes the strong spectral Euler limit. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ChargedBridge UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
namespace UV.ChargedSurvival

open UV.RadialHeatOrder

structure Majorant (V f g : ℝ → ℝ) (C : ℝ) : Prop where
  cont : Continuous f
  zero : 0≤f 0
  one : 0≤f 1
  cost : 0≤C
  d1 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (g x) x
  d2 : ∀ x ∈ Ioo (0:ℝ) 1, ∃ z, HasDerivAt g z x ∧ z ≤ C + V x * f x

variable {u d f g V w : ℝ → ℝ} {C t a : ℝ}

theorem Majorant.step (m : Majorant V f g C) (s : Step u d w V t)
    (ht : 0<t) (ha : 0≤a) (hv : ∀ x, 0≤V x)
    (hw : ∀ x∈Icc (0:ℝ) 1, w x ≤ f x+a*C) :
    ∀ x∈Icc (0:ℝ) 1, u x ≤ f x+(a+t)*C := by
  have hm := mul_nonneg (add_nonneg ha ht.le) m.cost
  have h := UV.ExpandedRadialOperator.scalar_barrier_principle (h:=1)
    (fun x => f x+(a+t)*C-u x) (fun x => g x-d x)
    ((m.cont.add continuous_const).sub s.cont).continuousOn
    (by simpa only [s.zero,sub_zero] using add_nonneg m.zero hm)
    (by simpa only [s.one,sub_zero] using add_nonneg m.one hm)
    (fun x hx => ((m.d1 x hx).add_const _).sub (s.ode x hx).1)
    (fun x hx hn => by
      obtain ⟨z,hz,hz'⟩ := m.d2 x hx
      refine ⟨_,?_,hz.sub (s.ode x hx).2⟩
      have he : t⁻¹*(t*C)=C := by field_simp
      have hl := mul_lt_mul_of_pos_left (sub_neg.mp hn) (inv_pos.mpr ht)
      have hr := mul_le_mul_of_nonneg_left (hw x (Ioo_subset_Icc_self hx)) (inv_pos.mpr ht).le
      have hq : V x * f x ≤ V x * u x :=
        mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right hm).trans (sub_neg.mp hn).le) (hv x)
      nlinarith only [hl,hr,he,hq,hz'])
  exact fun x hx => sub_nonneg.mp (h x hx)

variable {J : AngularCharge} (b : ChargedBasis J)
local notation "VJ" => potential (3*angularScale J)

theorem iterate_drift (m : Majorant VJ f g C) (ht : 0<t) (n : ℕ) :
    ∃ w : ℝ → ℝ, ∃ hw : Continuous w,
      (stepOp b t)^[n] (regularRadial f m.cont) = regularRadial w hw ∧
        ∀ x∈Icc (0:ℝ) 1, w x ≤ f x+(n:ℝ)*t*C := by
  induction n with
  | zero => exact ⟨f,m.cont,rfl,fun x _ => by simp⟩
  | succ n ih =>
    obtain ⟨w,hw,he,hb⟩ := ih
    obtain ⟨u,d,hc,hz,ho,hu,hd⟩ := charged_resolvent_continuous_ode (angularScale_pos J)
      b.basis (fun i => (b.energy i)⁻¹) b.eigen ht w hw
    have s : Step u d w VJ t := ⟨hc,hz,ho,hd⟩
    refine ⟨u,hc,?_,?_⟩
    · rw [Function.iterate_succ_apply',he]
      exact Lp.ext (EventuallyEq.trans hu (EventuallyEq.symm (regularRadial_coe _ hc)))
    simp only [Nat.cast_succ,add_mul,one_mul]
    simpa only [add_mul] using m.step s ht (mul_nonneg (Nat.cast_nonneg n) ht.le)
      (charged_potential_nonnegative _) hb


theorem drift (m : Majorant VJ f g C) (ht : 0<t) {r : ℝ} (hr : r∈Ioc 0 1) :
    (∫ x, (data b).heatKernel t r x*f x ∂radialMeasure) ≤ f r+t*C := by
  let F := regularRadial f m.cont
  let G := F + (t*C) • unitVector
  let U (n : ℕ) := (stepOp b (t/n))^[n] F
  have hv : Tendsto U atTop (𝓝 ((data b).heat t F)) :=
    realRadialHeat_euler_limit (angularScale_pos J) b.basis (fun i => (b.energy i)⁻¹)
      b.eigen ht.le F
  have hG : ∀ᵐ x ∂radialMeasure, G x = f x+t*C := by
    filter_upwards [regularRadial_coe f m.cont,Lp.coeFn_add F ((t*C) • unitVector),
      Lp.coeFn_smul (t*C) unitVector,unitVector_coe] with x hf hs hm hu
    rw [show G x = _ from hs,Pi.add_apply,hm,Pi.smul_apply,smul_eq_mul,hu,mul_one]
    exact congrArg (·+_) hf
  have h : nonnegativeRadial (G - (data b).heat t F) := by
    apply nonnegativeRadial_isClosed.mem_of_tendsto (tendsto_const_nhds.sub hv)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hpos : (0:ℝ)<n := by exact_mod_cast hn
    obtain ⟨w,hw,he,hb⟩ := iterate_drift b m (div_pos ht hpos) n
    have hU : ∀ᵐ x ∂radialMeasure, U n x = w x := by
      unfold U F;rw [he]; exact regularRadial_coe w hw
    change nonnegativeRadial (G-U n)
    filter_upwards [hG,hU,Lp.coeFn_sub G (U n),ae_restrict_mem (s:=Ioc (0:ℝ) 1) measurableSet_Ioc]
      with x hg hu hs hx
    rw [hs,Pi.sub_apply,hg,hu]
    exact sub_nonneg.mpr (by simpa only [mul_div_cancel₀ _ hpos.ne'] using hb x (Ioc_subset_Icc_self hx))
  have hi : ∀ᵐ x ∂radialMeasure, ⟪heatColumn (data b) ht x,F⟫ ≤ f x+t*C := by
    filter_upwards [hG,h,Lp.coeFn_sub G ((data b).heat t F),
      (data b).heatKernel_realization ht F] with x hg he hs hx
    rw [hs,Pi.sub_apply,hg,hx] at he
    rw [realization]
    exact sub_nonneg.mp he
  have hc : Continuous (fun x => ⟪heatColumn (data b) ht x,F⟫) :=
    (heatColumn_continuous _ ht).inner continuous_const
  have hle : ⟪heatColumn (data b) ht r,F⟫ ≤ f r+t*C :=
    min_eq_left_iff.mp (Measure.eqOn_Ioc_of_ae_eq volume (hi.mono fun _ hx => min_eq_left hx)
      (hc.inf (m.cont.add continuous_const)).continuousOn hc.continuousOn hr)
  rw [realization] at hle
  exact le_of_eq_of_le (integral_congr_ae ((regularRadial_coe f m.cont).mono fun x hx =>
    congrArg ((data b).heatKernel t r x * ·) hx.symm)) hle

end UV.ChargedSurvival
