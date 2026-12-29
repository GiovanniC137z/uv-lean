import UV.OpticalEndpointFormStrictDrop
import UV.OpticalEndpointFormCorrelation

/-! The small-hopping theorem at the same parameters as the full semibounded realization. Isolation is a strict form gap on the orthogonal complement of all minimizers. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band
open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder Decay
variable {cal:Bool} (M:Model cal) (d:Chart) (j:ℤ) (e:ℝ) {n:ℕ}
variable (s:M.E.detPower<2)

abbrev fullSpace:=Chart.Space (Hilbert (fibres 1))
abbrev full (g t:ℝ):=fieldQ M d j e s one_unit g t
abbrev relative (g t:ℝ):=Relative (entrance d 1) (diag M d j e 1) (hop M d e s one_unit g) t

def Ground (g t:ℝ) (c:Closed (entrance d 1) (full M d j e s g t)):Prop:=
  ∃ μ:ℝ,Bottom (entrance d 1) (full M d j e s g t) μ ∧ Isolated c μ ∧
    (∀ x w,c.graph t x w→(μ-t)*‖x‖^2≤⟪x,w⟫.re) ∧
    ∃ v:c.Y,‖c.j v‖=1 ∧ Minimal c μ v ∧ c.graph t (c.j v) ((μ-t) • c.j v) ∧
      InSector d neutral (c.j v) ∧ (g≠0→μ<β d j+t ∧ HasPair d (c.j v)) ∧
      PositiveEndpoints c μ (c.j v)

theorem attain_ground (b:M.E.b=0) {t g:ℝ} (r:relative M d j e s 1 t)
    (l:|g|<window (β d j) (threshold M) t) (c:Closed (entrance d 1) (full M d j e s g t)):
    Ground M d j e s g t c:=by
  have a:=ground_trial M d j e s one_unit r l
  obtain ⟨μ,f⟩:=ground_bottom M d j e s one_unit r l
  obtain ⟨k,v,w,m,z⟩:=isolation M d j e s one_unit r l c f
  refine ⟨μ,f,k,?_,v,w,m,z,neutral_ground M d j e s one_unit r l c f m,?_,endpoints c a f w⟩
  · intro x y h
    obtain ⟨u,rfl,q⟩:=c.pairing t h
    linarith only [f.lift c u,q]
  intro u
  have y:=strict_drop M d j e s r l c f b u
  exact ⟨y,lowered M d j e s one_unit r l c f y m w⟩

theorem every_real (g:ℝ):∃ t:ℝ,relative M d j e s g t ∧
    ∃ c:Closed (entrance d 1) (full M d j e s g t),c.Hamiltonian t:=by
  exact charged (turn M g) s e one_unit d j

theorem small (b:M.E.b=0):
    ∃ δ:ℝ,0<δ ∧ ∀ g:ℝ,|g|<δ→∃ t:ℝ,relative M d j e s g t ∧
      ∃ c:Closed (entrance d 1) (full M d j e s g t),c.Hamiltonian t ∧ Ground M d j e s g t c:=by
  obtain ⟨t,r,_⟩:=every_real M d j e s 1
  refine ⟨window (β d j) (threshold M) t,window_pos (reference d j).1 (positive_threshold M) r.1,
    fun g l=>?_⟩
  have a:=ground_trial M d j e s one_unit r l
  exact ⟨t,rel M d j e s one_unit r l,a.close,a.close.hamiltonian t a,
    attain_ground M d j e s b r l a.close⟩

end Lowest

end UV.WilsonForm
