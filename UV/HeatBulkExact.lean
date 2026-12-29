import UV.HeatBulkChoose
import UV.HeatBulkCap
import UV.ZeroKuboLogBound

/-! Mixed fourth-order control for the true determinant. This estimate is uniform in the period and requires only a two-point estimate on a single line. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Fluctuation
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
variable {c p q:ℝ}

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft.Chord
open Periodic FiniteHop UV.BoundedHop
variable {R a M:ℝ} {hr:0<R}
variable {F:Ω→Sign→Connection (frame hr)} {B:Connection (frame hr)}
  {G H:Ω→Sign→Connection (frame hr)} (ha:0<a) (hb:Spaced (frame hr))
  (h:Clocks μ M F) (e:ℝ)
  (hp:∀ x s z,(G x s).A z=(F x s).A z+B.A z)
  (hn:∀ x s z,(H x s).A z=(F x s).A z-B.A z)
variable {I:Type} {ε m n:ℝ} (P:Partition (frame hr) ε I)
    (hm:0<m) (hg:0<n) (he:n=m/cushion a M)


def response (ha:0<a) (m e:ℝ) (F G H:Ω→Sign→Connection (frame hr)) (x:Ω) (s:Sign):=
  (logAt ha e m (G x s)-logAt ha e m (F x s))+
    (logAt ha e m (H x s)-logAt ha e m (F x s))

include h ha hb hm hg he hp hn in
theorem mixed_exact {U:ℝ} (d:Controlled B U)
    (i:Integrable (fun x=>mixed (response ha m e F G H x)) μ):
    (∫ x, |mixed (response ha m e F G H x)| ∂μ)≤cost a hg*e^4*U:=by
  classical
  let ε:=fun n:ℕ=>1/((n:ℝ)+1)
  have hε:Tendsto ε atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have r (n:ℕ):ε n≤1:=by
    rw [show ε n=1/((n:ℝ)+1) from rfl,div_le_iff₀ (by positivity)]
    simp
  choose s hs using fun l=>exists_partition (frame hr) (show 0<ε l by unfold ε;positivity)
  let P:=fun l=>Classical.choice (hs l)
  choose y w a₁ a₂ a₃ using fun l=>at_grid ha hb h e hp hn (P l) hm hg he (r l) d
  refine cap i ?_ a₁ a₂ a₃
  intro x
  have t (A:Connection (frame hr)):=recover_log hb ha e m A P hε y
  have v (j:Sign):Tendsto (fun l=>trial (grid (P l) a m e (y l) F)
      (grid (P l) a m e (y l) G) (grid (P l) a m e (y l) H) x j) atTop
        (𝓝 (response ha m e F G H x j)):=
    ((t (G x j)).sub (t (F x j))).add ((t (H x j)).sub (t (F x j)))
  exact ((v up).sub (v none)).add ((v down).sub (v none))

end Fluctuation
end UV.HeatBulk
