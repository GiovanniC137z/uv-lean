import UV.OpticalEndpointRotorJoint
import UV.OpticalEndpointSpinMask

/-! A measurable unit spin frame even when the twist takes a lattice mode through zero, and a uniform bound for the full spin Green function. -/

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
variable (M : Model)
open UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator
variable {Ω : Type} [MeasurableSpace Ω] (p : Ω→M.Path)

theorem bearing_m : Measurable (fun x : Spatial=>(bearing x).val) := by
  have h : Measurable (fun x : Spatial=>
      if x=0 then EuclideanSpace.single (0 : Fin 3) (1:ℝ) else ‖x‖⁻¹ • x) :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (measurable_id.norm.inv.smul measurable_id)
  convert h using 1
  funext x
  by_cases k : x=0 <;> simp [bearing,k]

theorem tile_m (i j : Bool) (a b : Slot) : Measurable (fun x=>tile x i j a b) := by
  by_cases h : i=j
  · simp only [tile,if_pos h]
    exact measurable_const
  simp only [tile,if_neg h]
  have v : Continuous (fun x : Spatial=>readSpin a b (band i * alphaMap x)) :=
    (readSpin a b).continuous.comp (continuous_const.mul alphaMap.continuous)
  exact v.measurable.comp bearing_m

def varyingFrame {y : Ω→Spatial} {k : Ω→Site} (hy : Measurable y) (hk : Measurable k)
    (i j : Bool) (a b : Slot) : M.Mask p :=
  Mask.fixed p (fun u=>tile (M.momentum (k u)+y u) i j a b)
    ((tile_m i j a b).comp (((measurable_of_countable M.momentum).comp hk).add hy)) zero_le_one
    (fun _=>(spin_bound _ _ _).trans (tile_unit _ _ _))

def varyingFlight (y : Ω→Spatial) (φ : Ω→ℝ→ℂ) (k : Ω→Site) (i j : Bool) (t s : Ω→ℝ) (u : Ω) :=
  (M.placed (y u)).G (p u) (φ u) (k u) i j (M.clip (t u)) (M.clip (s u))

theorem varying_flight_price {y : Ω→Spatial} (hy : Measurable y) (φ : Ω→ℝ→ℂ) (k : Ω→Site) (i j : Bool) (t s : Ω→ℝ)
    (hp : Measurable p) (hk : Measurable k) (ht : Measurable t) (hs : Measurable s)
    (m : Measurable (Function.uncurry φ)) (c : ∀ u,Continuous (φ u)) (h : ∀ u t,‖φ u t‖=1) :
    ∃ H : M.Mask p,H.value=M.varyingFlight p y φ k i j t s := by
  obtain ⟨C,hC,b⟩:=M.uniform_dressed_bound
  refine ⟨⟨M.varyingFlight p y φ k i j t s,
    M.varying_G_m hy hp hk m c i j (M.clip_m.comp ht) (M.clip_m.comp hs),Power.linear C hC.le,?_⟩,rfl⟩
  intro u a
  rw [pay_linear,←ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal (b (y u) _ a _ (c u) (h u) (k u) i j _ (M.clip_in _) _ (M.clip_in _))

theorem varying_spin_price {y : Ω→Spatial} (hy : Measurable y) (φ : Ω→ℝ→ℂ) (k : Ω→Site) (a b : Slot) (t s : Ω→ℝ)
    (hp : Measurable p) (hk : Measurable k) (ht : Measurable t) (hs : Measurable s)
    (m : Measurable (Function.uncurry φ)) (c : ∀ u,Continuous (φ u)) (h : ∀ u t,‖φ u t‖=1) :
    ∃ H : M.Mask p,H.value=fun u=>(M.placed (y u)).spinG (p u) (φ u) (k u) (M.clip (t u)) (M.clip (s u)) a b := by
  choose W w using fun i j=>M.varying_flight_price p hy φ k i j t s hp hk ht hs m c h
  let J:=fun i j=>(W i j).mul (M.varyingFrame p hy hk i j a b)
  refine ⟨((J false false).add (J true false)).add ((J false true).add (J true true)),?_⟩
  funext u
  simp only [Mask.add,J,Mask.mul,w]
  rfl

end Model

end UV.OpticalMoment
