import UV.PairDiracExternal
import UV.PairDiracPole

/-! Two opposite plane transfers with fixed unit directions. The
proper graph, divided by the Maxwell square, extends continuously
to zero on each ray. No projector is evaluated by a limiting choice
on an exceptional internal set of positive measure. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {E Ω δ : Type} [Fintype E] [DecidableEq E] [Fintype δ] {n : ℕ}
    {A : E → Fin n → ℝ} (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace δ)
    (R : WilsonIncidenceBasis A) (a b : E → Direction)
    [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν]
    {F : Data (Leg E Bool) → Ω → ℂ} {L : ℝ}
    (e u v : Direction)

def opposite (e : Direction) : Direction := ⟨-e.val,by rw [norm_neg,e.property]⟩

def beam (r : ℝ) : Data Bool :=
  (fun j => if j then v else u,fun j => if j then opposite e else e,fun _ => r)

theorem beam_cont : Continuous (beam e u v) :=
  continuous_const.prodMk (continuous_const.prodMk (continuous_pi fun _ => continuous_id))

theorem beam_momenta (r : ℝ) :
    transfers (beam e u v r) false = r • e.val ∧
    transfers (beam e u v r) true = -(r • e.val) ∧ ‖r • e.val‖^2 = r^2 := by
  refine ⟨rfl,?_,by rw [norm_smul,e.property,mul_one,Real.norm_eq_abs,sq_abs]⟩
  exact smul_neg r e.val

theorem beam_probes (L : ℝ) : Continuous (fun r => probes T L (beam e u v r)) := by
  refine continuous_finset_prod _ (fun i _ => (shell_cont T L).comp ?_)
  change Continuous (fun r => r • (if i then opposite e else e).val)
  exact continuous_id.smul continuous_const

def Quadratic (f : ℝ → ℂ) :=
  ∃ g : RayValue,∀ r : ℝ,f r=(r:ℂ)^2*g.val r

theorem soft_limit (hL : 0<L) (h : Bound ν F) (hc : Limit ν F)
    (hg : ProperGraph A) {d : ℝ → Fin n → OSFourSpace} (hd : Continuous d) :
    Quadratic (fun r => ∫ p,density T R a b L F (fun _ => true) maxwell
      (beam e u v r) (d r) p ∂(freeMeasure R).prod ν) := by
  have hq := graph_limit T R a b hL h hc hg (beam_cont e u v).continuousAt hd
  refine ⟨⟨fun r => probes T L (beam e u v r) * (∫ p,
    graph T R a b L F (fun _ _ => 1) (beam e u v r) (d r) p ∂(freeMeasure R).prod ν),
    (beam_probes T e u v L).continuousAt.mul hq⟩,fun r => ?_⟩
  dsimp only
  rw [closed_formula,integral_const_mul,Fintype.prod_bool]
  simp only [beam,lengthAt,Complex.ofReal_mul]
  ring

theorem quadratic_limit {f : ℝ → ℂ} (h : Quadratic f) :
    f 0=0 ∧ ∃ z : ℂ,Tendsto (fun r : ℝ => f r/(r:ℂ)^2) (𝓝[>] 0) (𝓝 z) := by
  obtain ⟨g,hg⟩ := h
  refine ⟨by simp [hg],g.val 0,?_⟩
  have hc : ContinuousAt g.val 0 := g.property
  apply (hc.continuousWithinAt (s:=Ioi 0)).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [hg,mul_div_cancel_left₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
    (ne_of_gt (mem_Ioi.mp hr))))]

end UV.PairPlane.Diagonal
