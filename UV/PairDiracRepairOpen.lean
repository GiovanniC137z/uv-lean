import UV.PairDiracRepairEnds

/-! Open lines between charged tests. The auxiliary finite measure may be the product of all vertex times on the slab, including the empty product. Spin indices are retained until the finite contraction. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 3400000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {T : ℝ}
    {n : ℕ} (M : Model)

structure Times (Y : Type) [MeasurableSpace Y] (n : ℕ) where
  inTime : Fin n → Y → ℝ
  outTime : Fin n → Y → ℝ
  hin : ∀ i,Measurable (inTime i)
  hout : ∀ i,Measurable (outTime i)

structure Packet (X : Type) [MeasurableSpace X] where
  test : Test
  shift : X → Site
  shift_meas : Measurable shift

variable (D : Fin n → Segment X T) (s : Times Y n) (f g : Packet X)

def runOpen (x : X) (z : Site × Y) : ℂ :=
  conj (f.test.val (z.1 + f.shift x)) * g.test.val (z.1 + g.shift x) *
  ∏ i,(chargedEdge M (D i) x z.1).val (s.inTime i z.2) (s.outTime i z.2)

theorem run_meas :
    Measurable (fun z : X × Site × Y => runOpen M D s f g z.1 z.2) := by
  have hv (h : Packet X) : Measurable (fun z : X × Site × Y =>
      h.test.val (z.2.1 + h.shift z.1)) :=
    (measurable_of_countable h.test.val).comp
      ((measurable_fst.comp measurable_snd).add (h.shift_meas.comp measurable_fst))
  refine Measurable.mul ((Complex.continuous_conj.measurable.comp (hv f)).mul (hv g)) ?_
  exact Finset.measurable_fun_prod _ fun i _ =>
    charged_pull M (D i) measurable_fst (measurable_fst.comp measurable_snd)
      ((s.hin i).comp (measurable_snd.comp measurable_snd))
      ((s.hout i).comp (measurable_snd.comp measurable_snd))

theorem run_section (x : X) : Measurable (runOpen M D s f g x) := by
  have h := (run_meas M D s f g).comp
    ((show Measurable (fun _ : Site × Y => x) from measurable_const).prodMk measurable_id)
  simpa only [Function.comp_def,id_eq] using h

theorem run_bound (c : Fin n → X → ℝ) (hc : ∀ i,BoundedSite (D i).source (c i))
    (ν : Measure Y) [IsFiniteMeasure ν] (x : X) :
    Absolute (Measure.count.prod ν) (runOpen M D s f g x)
      (ν.real univ*(f.test.cost+g.test.cost) * ∏ i,2*c i x) := by
  have hn (i : Fin n) := ((D i).source.nonneg x 0).trans (hc i x 0)
  refine two_tests (A:=runOpen M D s f g x) f.test g.test (f.shift x) (g.shift x)
    (run_section M D s f g x) _
    (Finset.prod_nonneg (fun i _ => mul_nonneg (by norm_num) (hn i))) (fun j y => ?_)
  unfold runOpen
  rw [norm_mul,norm_mul,Complex.norm_conj,norm_prod]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.prod_le_prod (fun i _ => norm_nonneg _)
  intro i _
  exact ((chargedEdge M (D i) x j).bounded (s.inTime i y) (s.outTime i y)).trans
    (mul_le_mul_of_nonneg_left (hc i x j) (by norm_num))

end UV.FixedShell
