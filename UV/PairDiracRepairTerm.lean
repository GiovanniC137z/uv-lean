import UV.PairDiracRepairWiring

/-! A single Wick-contracted coefficient can retain any finite array of independent real and lattice variables. Products below use product measures and preserve the actual integrands. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

structure Term where
  base : Type
  [ms : MeasurableSpace base]
  μ : Measure base
  [sf : SFinite μ]
  val : base → ℂ

attribute [instance] Term.ms Term.sf

namespace Term

def good (u : Term) := Integrable u.val u.μ
def value (u : Term) := ∫ z,u.val z ∂u.μ
def mass (u : Term) := ∫ z,‖u.val z‖ ∂u.μ
def constant (c : ℂ) : Term where
  base := Unit
  μ := Measure.dirac ()
  val _ := c

def scale (c : ℂ) (u : Term) : Term where
  base := u.base
  μ := u.μ
  val z := c*u.val z

def mul (u v : Term) : Term where
  base := u.base × v.base
  μ := u.μ.prod v.μ
  val z := u.val z.1 * v.val z.2

theorem good_mul {u v : Term} (hu : u.good) (hv : v.good) : (u.mul v).good :=
  Integrable.mul_prod hu hv

theorem value_mul (u v : Term) : (u.mul v).value = u.value*v.value :=
  integral_prod_mul u.val v.val

theorem mass_mul (u v : Term) : (u.mul v).mass = u.mass*v.mass := by
  simp only [mul,mass,norm_mul]
  exact integral_prod_mul (fun x => ‖u.val x‖) (fun y => ‖v.val y‖)

theorem value_scale (c : ℂ) (u : Term) : (u.scale c).value = c*u.value :=
  integral_const_mul _ _

theorem good_scale {u : Term} (hu : u.good) (c : ℂ) : (u.scale c).good :=
  Integrable.const_mul hu c

theorem good_const (c : ℂ) : (constant c).good := by
  change Integrable (fun _ : Unit => c) (Measure.dirac ())
  exact integrable_const _

theorem value_const (c : ℂ) : (constant c).value=c := by simp [value,constant]

variable {n : ℕ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (p : Parameters) (L : Fin n → Line) (ρ : Measure X) [IsFiniteMeasure ρ]
    (μ : Measure Y) [SFinite μ] (A : Sample n X → Y → ℂ)

def graph : Term where
  base := Sample n X × Y
  μ := ((photons (Fin n)).prod ρ).prod μ
  val := combined p.model L A

theorem graph_good {l} (h : Diagram p μ A l) (hw : Matched p.model L l) :
    (graph p L ρ μ A).good := by
  obtain ⟨_,hi,_⟩ := graph_bound p L ρ h hw
  exact hi
end Term

end UV.FixedShell
