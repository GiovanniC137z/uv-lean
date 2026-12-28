import UV.ZeroBoxVertex
import UV.ZeroBoxSlots
import UV.ZeroBoxIncidence
import UV.ZeroBoxPrice

/-! Subtract the volume corrections before pricing any singular line. Each incidence receives its gain at the correct charged corner, including both incidences of a self-edge. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open UV.SectorPlane.CTPacketGraph
variable {E : Type} {n : ℕ} [Fintype E] [DecidableEq E]
  (G : CTPacketGraph E n) (R : WilsonIncidenceBasis G.Row)
variable (L : E → CTPhoton) {T : Type} [Fintype T] [DecidableEq T]
local notation "Corner" => Option (Fin n)
local notation "End" => E × Bool
local notation "Leg" => (E × Bool) ⊕ T

variable {Z : Type} [MeasurableSpace Z] [TopologicalSpace Z] [BorelSpace Z]
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {H : RootedHopping ι} {m : ℝ} {q : Z → E → V} {t : Z → T → V}
  {F : Option (Fin n) → ℝ → (((E × Bool) ⊕ T) → OSFourSpace) → ℂ} {f : Option (Fin n) → (((E × Bool) ⊕ T) → OSFourSpace) → ℂ} {u : Z → ℂ}

def charged (q : Z → E → V) (t : Z → T → V) (u : Z → ℂ)
    (f : Option (Fin n) → (((E × Bool) ⊕ T) → OSFourSpace) → ℂ) (z : Z) :=
  u z*∏ c,f c (momenta (q z) (t z))

def chargedBox (q : Z → E → V) (t : Z → T → V) (u : Z → ℂ)
    (F : Option (Fin n) → ℝ → (((E × Bool) ⊕ T) → OSFourSpace) → ℂ) (d : ℝ) :=
  charged q t u (fun c => F c d)

theorem charged_estimates (hm : 0<m) (hq : Continuous q) (ht : Continuous t)
    (hu : Regular q u) (hc : ∀ c,Vertex H m (chargeRole G L c) (F c) (f c)) :
    Estimates G L q (chargedBox q t u F) (charged q t u f) := by
  let y := fun z => momenta (q z) (t z)
  have hy : Continuous y := momenta_cont hq ht
  have hh := fun c => vertex_estimate hm (hc c)
  obtain ⟨A,ha⟩ := hu.1.2
  have hb : ∀ z,‖u z‖≤max 0 A := fun z => (ha z).trans (le_max_right ..)
  have hg : Continuous (fun z => ∏ c,f c (y z)) :=
    continuous_finset_prod _ fun c _ => (hh c).2.2.1.comp hy
  refine ⟨(unchanged (le_max_left 0 A) hb).mul
    (finite_product (fun c d z => F c d (y z)) (fun c z => f c (y z))
      (fun c => (hh c).1.comp y)),?_,hu.1.1.mul hg.measurable,?_,?_⟩
  · intro d _ _
    exact hu.1.1.mul (Finset.measurable_prod _ fun c _ => ((hh c).2.1 d).comp hy.measurable)
  · choose B hB he using fun c => (hh c).2.2.2
    have hD : 0≤∏ c,B c := Finset.prod_nonneg fun _ _ => hB _
    refine ⟨max 0 A * ∏ c,B c,by positivity,fun z => ?_⟩
    rw [charged,norm_mul,norm_prod,←price_all G L (q z) (t z),mul_assoc,
      ←Finset.prod_mul_distrib]
    apply mul_le_mul (hb z) _ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (le_max_left ..)
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun c _ => he c _)
  exact fun z hz => (hu.2 z hz).mul hg.continuousAt

end UV.BoxLimit