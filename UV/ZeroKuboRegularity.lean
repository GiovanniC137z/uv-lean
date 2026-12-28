import UV.ZeroKuboPerturb

/-! Strong convergence of real harmonic samples on a fixed torus suffices for the unexpanded weight and its ordinary logarithm. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open UV.BoundedHop UV.CellSpectrum Cells
variable {b : Frame} {a : ℝ} (hb : Spaced b) (ha : 0<a) (e m : ℝ)
    {α : Type} {l : Filter α} {F : α → Connection b} {G : Connection b}
def UniformField (F : α → Connection b) (l : Filter α) (G : Connection b) :=
  ∀ c : ℝ,0<c → ∀ᶠ t in l,∀ x,‖(F t).A x-G.A x‖≤c

include hb
theorem weight_limit (h : UniformField F l G) :
    Tendsto (fun t => weightAt ha e m (F t)) l (𝓝 (weightAt ha e m G)) := by
  let K (U : Connection b) := UV.BoundedHop.kernel b ha U.toField 0 e
  have hh : ∀ c : ℝ,0<c → ∀ᶠ t in l,∀ x y,‖(K (F t)).val x y-(K G).val x y‖≤c := by
    intro c hc
    have hg := expense_nn a 1
    let u := c/(1+|e| *expense a 1)
    have hu : 0<u := by unfold u;positivity
    filter_upwards [h u hu] with t ht
    intro x y
    apply (kernel_gap ht hb ha e x y).trans
    have he : u*(1+|e| *expense a 1)=c := div_mul_cancel₀ _ (by positivity)
    linarith
  have h' : Tendsto (fun t => (weightAt ha e m (F t):ℂ)) l (𝓝 (weightAt ha e m G:ℂ)) := by
    simp_rw [exact_weight]
    exact restored_limit (spinVolume b) m (blockBasis (position b)) _ _ hh
  exact (Complex.continuous_re.tendsto _).comp h'

theorem log_limit (h : UniformField F l G) :
    Tendsto (fun t => logAt ha e m (F t)) l (𝓝 (logAt ha e m G)) :=
  (weight_limit hb ha e m h).log (weight_pos ha e m G).ne'

end UV.SlabPhoton.Periodic
