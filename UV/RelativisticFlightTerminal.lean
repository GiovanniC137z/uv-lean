import UV.RelativisticFlightShell

/-! Realization of the compensated sum with random phases. The hypothesis is on each single jump before any integration. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {m T:ℝ}

def duration (T:ℝ):=((slab T).prod visits).real univ
theorem duration_nn (T:ℝ):0≤duration T:=measureReal_nonneg

theorem shift_bin (hm:0<m) (T:ℝ) (n:ℕ) (c:ℝ):
    (∫⁻ e,ENNReal.ofReal ((c*‖shift e.1‖)^2) ∂bins m T (n+1))≤
    ENNReal.ofReal ((c^2*duration T*(4/√π)*second)/4^n):=by
  have i:Integrable (fun e:Event=>‖shift e.1‖^2) (bins m T (n+1)):=by
    apply Integrable.mono_measure ((shift_int hm).comp_fst ((slab T).prod visits))
    exact (Measure.le_sum (bins m T) _).trans_eq (all_bins m T)
  simp_rw [mul_pow]
  rw [←ofReal_integral_eq_lintegral_ofReal (i.const_mul (c^2))
      (.of_forall fun _=>mul_nonneg (sq_nonneg _) (sq_nonneg _)),
    integral_const_mul,integral_fun_fst (fun z=>‖shift z‖^2),smul_eq_mul]
  simp_rw [shift_squared]
  rw [integral_prod_mul (fun v:ℝ=>1/v^2) (fun z:S=>‖z‖^2)]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (bin_inverse hm n) second_nn) (duration_nn T))
    (sq_nonneg c)).trans_eq (by ring)

theorem terminal {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {v:Slot→Track→E} {p:S} {c:ℝ} (hm:0<m) (T:ℝ)
    (a:∀ i,Measurable (v i)) (h:OddAt (swapAt (reflect p)) v)
    (b:∀ j w,‖v j w‖≤c*‖shift (mark j w).1‖):
    ∀ᵐ w ∂law m T,Summable fun s=>segment v s w:=by
  refine shell_convergence (bins m T) (reflect_mp m T p) (reflect_zero p) a h
    (g:=fun e=>(c*‖shift e.1‖)^2)
    (fun j w=>pow_le_pow_left₀ (norm_nonneg _) (b j w) _)
    ((measurable_const.mul (shift_m.comp measurable_fst).norm).pow_const _) ?_
    (fun n=>shift_bin hm T n c)
  have u:=duration_nn T
  have l:=second_nn
  positivity


end UV.Flight
