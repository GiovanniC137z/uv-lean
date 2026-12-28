import UV.OpticalEndpointSingletReturn
import UV.OpticalEndpointSingletLog
import UV.OpticalEndpointSingletContact
import UV.OpticalEndpointSingletExternal
import UV.OpticalEndpointSingletAction

/-! Each finite electric, scalar-character and quartic order has its own list of actual contraction integrals. All three zero couplings select the common optical vacuum. -/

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
open CircleClock RadialCut
attribute [local instance] RadialCut.lawProb radial_stationary

open UV.FixedShell (Coeff)
open UV.FixedShell.Coeff

abbrev MixedOrders := Triple.Index→List M.SourceGraph

variable (w : Bool) (l : ℤ) (N : ℕ) (d : Preparation)

def mixedOrd (A : M.MixedOrders) (a : Triple.Index) : Coeff :=
  (A a).map (fun q=>(q.applyWeight w).actual (fun _=>false) l N d)

def mixedGround (D : M.MixedOrders) (a : Triple.Index) : Coeff :=
  if a=0 then [M.constitutive.angularVacuum l N d] else M.mixedOrd w l N d D a

theorem mixed_good (A : M.MixedOrders) (a : Triple.Index) : Good (M.mixedOrd w l N d A a) := by
  intro t ht
  obtain ⟨q,_,rfl⟩:=List.mem_map.mp ht
  exact (q.applyWeight w).actual_absolute _ _ _ _

theorem singlet_positive (D : M.MixedOrders) :
    let V:=M.mixedGround w l N d D
    (∀ a,Good (V a)) ∧ 0<(sum (V 0)).re ∧ (sum (V 0)).im=0 := by
  intro V
  constructor
  · intro a
    unfold V mixedGround
    split
    · exact singleton (M.constitutive.vacuum_trace l N d)
    · exact M.mixed_good w l N d D a
  · simp only [V,mixedGround,if_true,sum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact M.constitutive.vacuum_positive l N d

theorem omega_singlet (vac tested : M.MixedOrders) (a : Triple.Index) :
    let D := M.mixedGround w l N d vac
    let A := M.mixedOrd w l N d tested
    let c := sum (D 0)
    let Q := Triple.divide c A D
    let L := Triple.connected D
    0<c.re ∧ c.im=0 ∧ Good (D a) ∧ Good (A a) ∧ Good (Q a) ∧ Good (L a) ∧
      ‖sum (Q a)‖≤FixedShell.Coeff.weight (Q a) ∧ ‖sum (L a)‖≤FixedShell.Coeff.weight (L a) ∧
      c*sum (Q a)+(∑ i : Triple.Less a,sum (D (a-i.val))*sum (Q i.val))=sum (A a) ∧
      (c*((Triple.total a:ℂ)*sum (L a))+
        (∑ i : Triple.Less a,sum (D (a-i.val))*((Triple.total i.val:ℂ)*sum (L i.val)))=
          (Triple.total a:ℂ)*sum (D a)) ∧
      ∀ R, Triple.Composite Q R→Good R ∧ ‖sum R‖≤FixedShell.Coeff.weight R := by
  intro D A c Q L
  obtain ⟨g,u,v⟩:=M.singlet_positive w l N d vac
  have nz : c≠0:=fun h=>ne_of_gt u (congrArg Complex.re h)
  have b:=M.mixed_good w l N d tested
  have q:=Triple.divide_good c b g
  exact ⟨u,v,g _,b _,q _,Triple.connected_good g _,abs_sum _,abs_sum _,
    Triple.divide_value nz A D a,Triple.connected_value nz a,fun _ h=>Triple.subtractions q h⟩

end Model

end UV.OpticalMoment
