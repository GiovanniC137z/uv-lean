import UV.OpticalEndpointSingletSmearing
import UV.OpticalEndpointGraphs

/-! Construct a smeared external insertion on either side of an arbitrary contraction. No restriction on the other lines or on the external insertion time. -/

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
open UV.FixedShell
variable {X : Type} [MeasurableSpace X] {n : ℕ} {μ : ℝ} {f : ℝ→Space}

def extScalar (μ : ℝ) (b : Bool) (f : ℝ→Space) (i : Fin n) (e : Bool) (q : M.Base X n × ℝ) :=
  let z:=q.1.2.2 i
  let s:=M.spatialTest μ b f (q.1.1.val q.2) q.2 z.1
  (wall z.2:ℂ)*(if e then conj s else s)

theorem ext_scalar_graph (h : 0<μ) (b : Bool) (hf : Continuous f) (i : Fin n) :
    M.Graph X n [i] [] M.slab (M.extScalar μ b f i false) ∧
      M.Graph X n [] [i] M.slab (M.extScalar μ b f i true) := by
  obtain ⟨C,U,u,a⟩:=M.test_packet h b hf
  let V : ℝ→ℂ:=fun _=>C
  have g : ∀ r∈Ioc (0:ℝ) 1,‖V r‖ ≤ C*M.E.cost.V r := by
    intro r hr
    rw [show V r=(C:ℂ) from rfl,Complex.norm_real,Real.norm_of_nonneg u.le]
    exact le_mul_of_one_le_right u.le (M.cost_one hr.1)
  let D : List (Fin n)→Bundle n:=fun l=>⟨l,fun _=>.moving U 0⟩
  have p (A B : List (Fin n)) :
      M.Graph X n A B M.slab (fun q=>M.meeting V (D A) (D B) (q.1,q.2,0)) :=
    .probes (.neutral measurable_const u.le g (D A) (D B)) 0
  constructor
  · convert p [i] [] using 1
    funext q
    simp only [meeting,V,D,tips,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      mul_one,one_mul,beamEnd,face,vertical,ratioAt,tip,packed,Bool.false_eq_true,if_false,
      pow_zero,Complex.ofReal_one,extScalar]
    rw [mul_left_comm,a]
  · convert p [] [i] using 1
    funext q
    simp only [meeting,V,D,tips,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      mul_one,one_mul,beamEnd,face,vertical,ratioAt,tip,packed,if_true,pow_zero,
      Complex.ofReal_one,extScalar]
    rw [mul_left_comm,←a,map_mul,Complex.conj_ofReal]

end Model

end UV.OpticalMoment
