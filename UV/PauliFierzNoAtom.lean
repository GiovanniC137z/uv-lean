import UV.PauliFierzBump

/-! No spectral atom at zero for a self-adjoint inverse of dense range. The argument does not require a gap in the spectrum of the inverse. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz.Spectral

set_option maxHeartbeats 1300000

open ContinuousLinearMap
variable {X:Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
variable {A:X →L[ℂ] X} (a:IsSelfAdjoint A) (u:X)

theorem bump_major {b:ℝ} (h:0<b) (w:X) :
    (law a u).real {t | t.val=0} ≤ ‖u‖*(‖u-A w‖+b*‖w‖):=by
  let S:Set ↥(spectrum ℝ A):={t|t.val=0}
  have hs:MeasurableSet S:=measurable_subtype_coe (measurableSet_singleton (0:ℝ))
  have k:Integrable (fun t=>bump b t.val) (law a u):=
    ((bump_cont b).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ _ in S,(1:ℝ) ∂law a u:=by rw [setIntegral_const,smul_eq_mul,mul_one]
    _ = ∫ t in S,bump b t.val ∂law a u:=by
      apply setIntegral_congr_fun hs
      intro t ht
      simp [bump,show t.val=0 from ht]
    _ ≤ ∫ t,bump b t.val ∂law a u := setIntegral_le_integral k (.of_forall fun _=>le_max_left ..)
    _ ≤ _:=by
      rw [int_law a u (bump_cont b).continuousOn]
      exact (Complex.re_le_norm _).trans ((norm_inner_le_norm ..).trans
        (mul_le_mul_of_nonneg_left (bump_apply a u w h) (norm_nonneg _)))

theorem law_away (hd:DenseRange A):∀ᵐ t ∂law a u, t.val≠0:=by
  let c:=(law a u).real {t|t.val=0}
  have k (y:X): c≤‖u‖*‖u-y‖:=by
    refine hd.induction_on (p:=fun z=>c≤‖u‖*‖u-z‖) y
      (isClosed_le continuous_const (by fun_prop)) ?_
    intro w
    have l:Tendsto (fun b:ℝ=>‖u‖*(‖u-A w‖+b*‖w‖)) (𝓝[>] 0) (𝓝 (‖u‖*‖u-A w‖)):=by
      simpa using (show Continuous (fun b:ℝ=>‖u‖*(‖u-A w‖+b*‖w‖)) from by fun_prop).continuousWithinAt
        (x:=0) (s:=Ioi (0:ℝ)) |>.tendsto
    exact ge_of_tendsto l (eventually_mem_nhdsWithin.mono fun _ h=>bump_major a u h w)
  have q:=k u
  rw [sub_self,norm_zero,mul_zero] at q
  rw [ae_iff]
  simp only [not_not]
  exact (measureReal_eq_zero_iff).mp (le_antisymm q measureReal_nonneg)

end UV.PauliFierz.Spectral
