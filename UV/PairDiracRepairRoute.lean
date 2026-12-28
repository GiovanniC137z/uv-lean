import UV.PairDiracRepairLayer
import UV.PairDiracRepairSew
import UV.PairDiracRepairAbsolute

/-! Joint measurability of the charged Fourier expression. The spatial routing functions can depend on all the independent photon variables. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 2800000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {X : Type} [MeasurableSpace X] {T : ℝ}
    (M : Model) {Y : Type} [MeasurableSpace Y]

def track (D : ℕ → Segment X T) (x : X) (j : Site) : Circuit :=
  fun i => chargedEdge M (D i) x j

theorem edge_pull (A : X → Site → Edge)
    (ha : ∀ j, Measurable (fun z : X × ℝ × ℝ => (A z.1 j).val z.2.1 z.2.2)) {x : Y → X} {j : Y → Site} {t s : Y → ℝ}
    (hx : Measurable x) (hj : Measurable j) (ht : Measurable t) (hs : Measurable s) :
    Measurable (fun y => (A (x y) (j y)).val (t y) (s y)) := by
  have h : Measurable (fun z : (X × ℝ × ℝ) × Site =>
      (A z.1.1 z.2).val z.1.2.1 z.1.2.2) :=
    measurable_from_prod_countable_left (ha)
  exact h.comp ((hx.prodMk (ht.prodMk hs)).prodMk hj)

theorem wave_pull (T : ℝ) (A : X → Site → Edge)
    (ha : ∀ j, Measurable (fun z : X × ℝ × ℝ => (A z.1 j).val z.2.1 z.2.2)) {x : Y → X} {j : Y → Site} {u s : Y → ℝ}
    (hx : Measurable x) (hj : Measurable j) (hu : Measurable u) (hs : Measurable s) :
    Measurable (fun y => headWave T (A (x y) (j y)) (u y) (s y)) := by
  have h : Measurable (fun z : Y × ℝ =>
      (A (x z.1) (j z.1)).val z.2 (s z.1) * openingFourierWave (u z.1) z.2) := by
    apply Measurable.mul
    · exact edge_pull A ha (hx.comp measurable_fst) (hj.comp measurable_fst)
        measurable_snd (hs.comp measurable_fst)
    · unfold openingFourierWave
      fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem port_pull (T : ℝ) (A : X → Site → Edge)
    (ha : ∀ j, Measurable (fun z : X × ℝ × ℝ => (A z.1 j).val z.2.1 z.2.2)) {x : Y → X} {j : Y → Site} {u v : Y → ℝ}
    (hx : Measurable x) (hj : Measurable j) (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun y => port T (A (x y) (j y)) (u y) (v y)) := by
  have h : Measurable (fun z : Y × ℝ =>
      headWave T (A (x z.1) (j z.1)) (u z.1) z.2 *
        openingFourierWave (-(v z.1)) z.2) := by
    apply Measurable.mul
    · exact wave_pull T A ha (hx.comp measurable_fst) (hj.comp measurable_fst)
        (hu.comp measurable_fst) measurable_snd
    · unfold openingFourierWave
      fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem charged_pull (d : Segment X T) {x : Y → X} {j : Y → Site} {t s : Y → ℝ}
    (hx : Measurable x) (hj : Measurable j) (ht : Measurable t) (hs : Measurable s) :
    Measurable (fun y => (chargedEdge M d (x y) (j y)).val (t y) (s y)) :=
  edge_pull (chargedEdge M d) (charged_meas M d) hx hj ht hs

theorem chain_pull (n : ℕ) (D : ℕ → Segment X T)
    {x : Y → X} {j : Y → Site} {u v : Y → ℝ} {w : Y → Wires n}
    (hx : Measurable x) (hj : Measurable j) (hu : Measurable u) (hv : Measurable v)
    (hw : Measurable w) :
    Measurable (fun y => chain T n (track M D (x y) (j y)) (u y) (v y) (w y)) := by
  induction n generalizing D u with
  | zero =>
    simpa only [chain,track] using (port_pull T (chargedEdge M (D 0)) (charged_meas M (D 0)) hx hj hu hv)
  | succ n ih =>
    have h := (cutWires n).measurable.comp hw
    have hq := port_pull T (chargedEdge M (D 0)) (charged_meas M (D 0)) hx hj hu h.fst
    have he := ih (fun i => D (i+1)) h.fst h.snd
    simpa only [chain,track,rest,Function.comp_def] using hq.mul he

abbrev TraceSpace (n : ℕ) := Site × ℝ × Wires (n+1)
abbrev traceLaw (n : ℕ) : Measure (TraceSpace n) := Measure.count.prod volume

def traceIntegrand (n : ℕ) (D : ℕ → Segment X T) (x : X) (z : TraceSpace n) :=
  loopPort T n (track M D x z.1) z.2

theorem trace_meas (n : ℕ) (D : ℕ → Segment X T) :
    Measurable (fun z : X × TraceSpace n => traceIntegrand M n D z.1 z.2) :=
  chain_pull M (n+1) D measurable_fst (measurable_fst.comp measurable_snd)
    (measurable_fst.comp (measurable_snd.comp measurable_snd))
    (measurable_fst.comp (measurable_snd.comp measurable_snd))
    (measurable_snd.comp (measurable_snd.comp measurable_snd))

end UV.FixedShell
