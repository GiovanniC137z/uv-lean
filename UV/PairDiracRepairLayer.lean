import UV.PairDiracRepairCausal
import UV.PairDiracRepairWaves

/-! A time-directed charged segment with the next spatial multiplier, indexed by the actual spatial and electromagnetic transfers. Incoming and outgoing times belong to one common slab. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

open SlabKernel

structure Vertex (X : Type) [MeasurableSpace X] (T : ℝ) where
  val : X → Site → ℝ → Spin
  mass : X → Site → ℝ
  nonneg : ∀ x j,0≤mass x j
  bound : ∀ x j t,t ∈ Icc 0 T → ‖val x j t‖ ≤ mass x j
  meas : ∀ j, Measurable (fun z : X × ℝ => val z.1 j z.2)

structure Segment (X : Type) [MeasurableSpace X] (T : ℝ) where
  source : Vertex X T
  site : X → Site → Site
  site_meas : ∀ j,Measurable (fun x => site x j)
  full : Bool
  pre : Bool
  left : Slot
  right : Slot

variable {X : Type} [MeasurableSpace X] {T : ℝ} (M : Model) (D : Segment X T)

def select (M : Model) (b : Bool) (j : Site) := if b then atSite M j else empty (atSite M j)

def siteGreen (x : X) (j : Site) := endpointGreen (select M D.full (D.site x j)) D.pre T

theorem site_green (j : Site) :
    Measurable (fun z : X × ℝ × ℝ => siteGreen M D z.1 j z.2.1 z.2.2) := by
  have h : Measurable (fun z : (ℝ × ℝ) × Site =>
      endpointGreen (select M D.full z.2) D.pre T z.1.1 z.1.2) :=
    measurable_from_prod_countable_left (fun k => endpoint_meas (select M D.full k) D.pre T)
  exact h.comp (measurable_snd.prodMk ((D.site_meas j).comp measurable_fst))

def raw (x : X) (j : Site) (t s : ℝ) :=
  (siteGreen M D x j t s * D.source.val x j s) D.left D.right

theorem raw_meas (j : Site) :
    Measurable (fun z : X × ℝ × ℝ => raw M D z.1 j z.2.1 z.2.2) :=
  (readSpin D.left D.right).continuous.measurable.comp
    ((site_green M D j).mul ((D.source.meas j).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))

theorem raw_norm (x : X) (j : Site) (t s : ℝ) (ht : t∈Icc 0 T) (hs : s∈Icc 0 T) :
    ‖raw M D x j t s‖ ≤ 2*D.source.mass x j := by
  apply (spin_bound D.left D.right _).trans
  exact (norm_mul_le _ _).trans (mul_le_mul (endpoint_bound _ _ ht hs)
    (D.source.bound x j s hs) (norm_nonneg _) (by norm_num))

open scoped Classical

def chargedEdge (x : X) (j : Site) : Edge where
  val t s := if (t,s) ∈ (Icc 0 T ×ˢ Icc 0 T) then raw M D x j t s else 0
  measurable := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_Icc.prod measurableSet_Icc
    · have h := (raw_meas M D j).comp
        ((show Measurable (fun _ : ℝ × ℝ => x) from measurable_const).prodMk measurable_id)
      simpa only [Function.comp_def] using h
  bound := 2*D.source.mass x j
  nonneg := mul_nonneg (by norm_num) (D.source.nonneg x j)
  bounded t s := by
    split_ifs with h
    · exact raw_norm M D x j t s h.1 h.2
    rw [norm_zero]; exact mul_nonneg (by norm_num) (D.source.nonneg x j)

theorem charged_meas (j : Site) :
    Measurable (fun z : X × ℝ × ℝ => (chargedEdge M D z.1 j).val z.2.1 z.2.2) :=
  by
    change Measurable (fun z : X × ℝ × ℝ => if z.2 ∈ (Icc 0 T ×ˢ Icc 0 T)
      then raw M D z.1 j z.2.1 z.2.2 else 0)
    refine Measurable.ite ?_ (raw_meas M D j) measurable_const
    exact (measurableSet_Icc.prod measurableSet_Icc).preimage measurable_snd

end UV.FixedShell
