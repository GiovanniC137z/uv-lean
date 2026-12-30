import UV.FreeBest

/-! A zero remainder forces equality with the normalized solution. Both the profile and its slope are determined on the entire closed interval. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.FreeSlope
open UV.FreeSlopeTip WeightedRadialCurvatureSource WeightedRadialCurvature AbsoluteContinuity

variable {C r t u : ℝ}

def W (C : ℝ) (f p : ℝ → ℝ) (r : ℝ) := f r*tangent C r-p r*best C r

variable {f p : ℝ → ℝ} (D : SourceFiniteCurvatureProfile f p) (H : normal C)
include D H

theorem solves (he : curvatureAction f (deriv p) 1 = 2*√C) :
    ∀ᵐ r ∂volume.restrict (Icc (0:ℝ) 1),deriv p r=w C r*f r := by
  have hz : (∫ r in Icc (0:ℝ) 1, excess C f p r)=0 := by linarith [free_action D H]
  have hi : 0 ≤ᶠ[ae (volume.restrict (Icc (0:ℝ) 1))] excess C f p := by
    filter_upwards [source_profile_positive_ae D] with r hr
    exact div_nonneg (sq_nonneg _) hr.le
  have hu := (setIntegral_eq_zero_iff_of_nonneg_ae hi (excess_int D H)).mp hz
  filter_upwards [source_profile_positive_ae D,hu] with r hr hs
  change excess C f p r=0 at hs
  rw [excess,div_eq_zero_iff] at hs
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hs.resolve_right hr.ne'))

theorem wronskian (he : curvatureAction f (deriv p) 1 = 2*√C) (hr : r∈Icc (0:ℝ) 1) :
    W C f p r=0 := by
  obtain ⟨hf,hp⟩ := action_ac D
  obtain ⟨hx,hy⟩ := action_ac (best_admissible H)
  have ac : AbsolutelyContinuousOnInterval (W C f p) 0 1 :=
    (hf.fun_mul hy).fun_sub (hp.fun_mul hx)
  have hd : ∀ᵐ s ∂volume.restrict (uIcc (0:ℝ) 1),HasDerivAt (W C f p) 0 s := by
    have hs := solves D H he
    have hp' := ac_ae_hasDerivAt hp
    rw [uIcc_of_le zero_le_one] at hp' ⊢
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm] at hs hp' ⊢
    filter_upwards [hs,ae_restrict_mem measurableSet_Ioo,hp']
      with s hs hu hd
    have hv := Ioo_subset_Ioc_self hu
    apply (((D.profile_derivative s hu).fun_mul (dTangent H hv)).fun_sub
      (hd.fun_mul (dBest H hv))).congr_deriv
    rw [hs]
    ring
  have sub' : uIcc (0:ℝ) r ⊆ uIcc (0:ℝ) 1 := uIcc_subset_uIcc left_mem_uIcc
    (by rwa [uIcc_of_le zero_le_one])
  rw [endpoints_equal_of_ae_deriv_zero (ac.mono sub')
    (ae_mono (Measure.restrict_mono sub' le_rfl) hd)]
  simp [W,D.profile_zero,D.slope_zero]

theorem best_unique (he : curvatureAction f (deriv p) 1 = 2*√C) :
    EqOn f (best C) (Icc 0 1) ∧ EqOn p (tangent C) (Icc 0 1) := by
  have hf : EqOn f (best C) (Icc 0 1) := by
    intro a ha
    rcases ha.1.eq_or_lt with h|h
    · subst a;simp [D.profile_zero,best]
    have hs : Icc a 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc h.le le_rfl
    have hp (r : ℝ) (hr : r∈Icc a 1) := best_pos H (sub h le_rfl hr)
    have hi : AbsolutelyContinuousOnInterval (fun r => (best C r)⁻¹) a 1 := by
      refine smooth_ac (g:=fun r => -tangent C r/best C r^2) ha.2
        (((tangent_cont H).mono hs).neg.div (((best_cont H).mono hs).pow 2)
          (fun r hr => pow_ne_zero 2 (hp r hr).ne')) ?_
      exact fun _ hr => (dBest H (sub h le_rfl hr)).fun_inv (hp _ hr).ne'
    have ac := (segment_ac D h ha.2).1.fun_mul hi
    have hd : ∀ᵐ s ∂volume.restrict (uIcc a 1),
        HasDerivAt (fun s => f s*(best C s)⁻¹) 0 s := by
      filter_upwards [segment_deriv D h ha.2,ae_restrict_mem measurableSet_uIcc] with s hv hu
      rw [uIcc_of_le ha.2] at hu
      have ht := hp s hu
      apply (hv.2.2.1.fun_mul ((dBest H (sub h le_rfl hu)).fun_inv ht.ne')).congr_deriv
      have hh := wronskian D H he (hs hu)
      unfold W at hh
      field_simp
      linarith only [hh]
    have eq := endpoints_equal_of_ae_deriv_zero ac hd
    rw [D.profile_one,best_outer H,inv_one,one_mul,←div_eq_mul_inv] at eq
    exact (div_eq_iff (hp a ⟨le_rfl,ha.2⟩).ne').mp eq.symm |>.trans (one_mul _)
  refine ⟨hf,?_⟩
  intro a ha
  rcases ha.1.eq_or_lt with h|h
  · subst a;simp [D.slope_zero,tangent]
  have hh := wronskian D H he ha
  rw [W,hf ha] at hh
  apply mul_right_cancel₀ (best_pos H ⟨h,ha.2⟩).ne'
  linarith only [hh]

end UV.FreeSlope
