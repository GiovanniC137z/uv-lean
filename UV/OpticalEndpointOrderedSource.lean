import UV.OpticalEndpointOrderedWave
import UV.OpticalEndpointOrderedProcess

/-! Maxwell coefficients for a single winding. The longitudinal primitive is the difference of the two endpoint values. The spatial current includes the entire lifted chord. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open SlabOrder

def sourceWave (p:M.Path) (a:Address) (n:LiftIndex) (z:Photon) : Option (Fin 3)→ℂ
  | none => M.face false p (M.clip a.1) z .gauss *
      (M.placeWave z.1 a.2.1-M.placeWave z.1 a.2.2)
  | some i => M.face false p (M.clip a.1) z .space /
      (M.pulse (p.val (M.clip a.1)):ℂ) *
      (inner ℝ (M.projected z.1 i) (M.cord a.2.1 a.2.2 n):ℂ) *
      M.flatMean z.1 a.2.1 (M.cord a.2.1 a.2.2 n)

theorem source_reverse (p:M.Path) (t:ℝ) (x y:Spatial) (n:LiftIndex) (z:Photon)
    (d:Option (Fin 3)) :
    M.sourceWave p (t,y,x) (-n) z d= -M.sourceWave p (t,x,y) n z d := by
  cases d with
  | none => simp only [sourceWave]; ring
  | some i =>
    simp only [sourceWave,M.flat_reverse]
    simp only [M.cord_rev,inner_neg_right,Complex.ofReal_neg]
    ring

variable {Ω:Type} [MeasurableSpace Ω] {p:Ω→M.Path} {a:Ω→Address} {n:Ω→LiftIndex} {z:Ω→Photon}
theorem place_m (hz:Measurable z) {x:Ω→Spatial} (hx:Measurable x) :
    Measurable (fun v=>M.placeWave (z v).1 (x v)) := by
  have m : Measurable (fun y:Site × Spatial=>M.placeWave y.1 y.2) :=
    measurable_from_prod_countable_right (fun k=>(M.placeWave_c k).measurable)
  exact m.comp (f:=fun v:Ω=>((z v).1,x v)) (hz.fst.prodMk hx)

theorem source_m (hp:Measurable p) (ha:Measurable a) (hn:Measurable n) (hz:Measurable z)
    (d:Option (Fin 3)) :
    Measurable (fun v=>M.sourceWave (p v) (a v) (n v) (z v) d) := by
  have ht:=M.clip_m.comp ha.fst
  have hx:=ha.snd.fst
  have hy:=ha.snd.snd
  cases d with
  | none => exact (M.face_m hp ht hz .gauss false).mul ((M.place_m hz hx).sub (M.place_m hz hy))
  | some i =>
    have hu:Measurable (fun v=>M.cord (a v).2.1 (a v).2.2 (n v)) :=
      (hy.sub hx).add ((measurable_of_countable M.cover).comp hn)
    have fm:Measurable (fun y:Site × Spatial × Spatial=>M.flatMean y.1 y.2.1 y.2.2) :=
      measurable_from_prod_countable_right (fun k=>(M.flatMean_c k).measurable)
    have pm:Measurable (fun y:Site × Spatial=>inner ℝ (M.projected y.1 i) y.2) :=
      measurable_from_prod_countable_right (fun k=>((continuous_const (y:=M.projected k i)).inner (𝕜:=ℝ) (continuous_id (X:=Spatial))).measurable)
    let u:=fun v=>M.cord (a v).2.1 (a v).2.2 (n v)
    have b:=pm.comp (f:=fun v:Ω=>((z v).1,u v)) (hz.fst.prodMk hu)
    have c:=fm.comp (f:=fun v:Ω=>((z v).1,(a v).2.1,u v)) (hz.fst.prodMk (hx.prodMk hu))
    exact (((M.face_m hp ht hz .space false).div
      (Complex.continuous_ofReal.measurable.comp (M.pulse_cont.measurable.comp (M.eval_m hp ht)))).mul
      (Complex.continuous_ofReal.measurable.comp b)).mul
      c

end Model

end UV.OpticalMoment
