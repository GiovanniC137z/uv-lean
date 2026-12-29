import UV.OpticalEndpointFormAsymptotic
import UV.OpticalEndpointFormRemove
import UV.OpticalEndpointFormAllPowers

/-! All real inverse moments for the full interacting eigenvector. Every exponential rate strictly inside the manuscript threshold is admitted, at arbitrary real coupling. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Decay
open Band

open UV.OpticalMoment UV.ThermalPair
variable {cal:Bool} (M:Model cal) (d:Chart) (j:ℤ) (e:ℝ) (s:M.E.detPower<2)
  {n:ℕ} {u:SpinFrame n} (h:unitFrame u)

abbrev entrance (d:Chart) (n:ℕ):=d.lift (embed (fibres n))
abbrev diag (n:ℕ):=d.diagonal (embed (fibres n)) (diagonalBlock M d j e n)
abbrev interaction:=d.potential (offBlock M s e h)

theorem diag_reg (n:ℕ):
    Regular (embed (fibres n)) (diagonalBlock M d j e n):=
  base_reg M d j e _ _ _ unit_le (maxwell_nn M)

theorem hop_reg:Fibre (offBlock M s e h):=
  (physicalLink M s e h).interaction_fibre (Oscillator.basis MaxwellMode)
    (species_inj false) (species_inj true)

variable {t f₀:ℝ}
    (w:Relative (entrance d n) (diag M d j e n) (interaction M d e s h) t)
    (A:Closed (entrance d n)
      (shifted (entrance d n) (diag M d j e n) (interaction M d e s h) t))
    (o:0<f₀) (p:Tendsto (fun r=>d.f r/r^4) (𝓝[>] (0:ℝ)) (𝓝 f₀))
    {v:Chart.Space (Hilbert (fibres n))} {E:ℝ} (eig:A.graph t v (E • v))
include w o p eig

theorem interacting_decay {c:ℝ} (a:0<c) (l:3*c< |(j:ℝ)|/f₀):
    exponentialMass c v ∧ moments v:=by
  obtain ⟨D,b,g⟩:=actual_floor M d j e s h
  have z:9*c^2<(j:ℝ)^2/f₀^2:=by
    have k:=pow_lt_pow_left₀ l (by positivity) (by decide:(2:ℕ)≠0)
    rw [div_pow,sq_abs] at k
    linarith only [k]
  obtain ⟨θ,r,y⟩:=exponential_bill (diag_reg M d j e n) w A (hop_reg M e s h) g
    a.le (show 0≤D+|E| by positivity) (limit d j E D s o p) z (away d j E s b) eig
  exact ⟨mass_of_bill r y,moments_of_bill a r y⟩

theorem interacting_moments (k:j≠0):moments v:=by
  have g:0< |(j:ℝ)|/f₀:=div_pos (abs_pos.mpr (Int.cast_ne_zero.mpr k)) o
  exact (interacting_decay M d j e s h w A o p eig (c:=|(j:ℝ)|/f₀/4) (by positivity) (by linarith)).2

end Decay

end UV.WilsonForm
