import UV.PauliFierzFreeDerivative
import UV.PauliFierzScores

/-! Strong free evolution on finite-exponential tests. Differentiation is justified on each open interval and the endpoint action is continuous. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

variable {f:Wave}

theorem free_derivative (h:Test f) {t:ℝ} (b:0<t):
    HasDerivAt (fun s=>embed (B.free_test s h).ket)
      (-embed (B.H x 0 (B.free_test t h).ket)) t:=by
  obtain ⟨N,a,C,p,g⟩:=(B.energy_test h).2.2
  have m:∀ᶠ s in 𝓝[≠] t, Major N a (C+C) (B.delta t s f):=by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds b)] with s hs
    refine ⟨add_nonneg g.nn g.nn,fun z l=>norm_le_zero_iff.mp ?_,fun z=>?_⟩
    · apply (B.delta_bd f hs.le b.le z).trans
      rw [g.zero z l,norm_zero,zero_add]
    rw [add_mul]
    exact (B.delta_bd f hs.le b.le z).trans (add_le_add (g.bd _) (g.bd _))
  have y:=ket_limit_zero (.of_forall fun s=>(B.delta_test h t s).1) p m (B.delta_lim f b)
  have q (s:ℝ):
      ‖slope (fun s=>embed (B.free_test s h).ket) t s - -embed (B.H x 0 (B.free_test t h).ket)‖^2=
      ∫ z,‖B.delta t s f z‖^2 ∂fock:=by
    rw [slope_def_module,sub_neg_eq_add,←free_act,←Complex.coe_smul,←map_sub,←map_smul,←map_add,
      embed_norm,←Test.ket_sub,←Test.ket_scale,←Test.ket_add]
    exact (B.delta_test h t s).square
  rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
  have v':=y.sqrt
  simp_rw [←q,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] at v'
  exact v'

end Charge

end UV.PauliFierz
