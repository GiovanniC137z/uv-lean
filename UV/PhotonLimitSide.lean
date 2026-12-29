import UV.PhotonLimitCov
import UV.PhotonLimitFaces

/-! Real linear subspaces of half-slab pairs and simultaneous space-time translations. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
variable (S:Cell)

abbrev Event:=ℝ×Spatial

def mirror:Submodule ℝ (Input×Input) where
  carrier:={x|S.Paired x.1 x.2}
  zero_mem':=Paired.zero _
  add_mem' :=by intro x y a b;exact Paired.add a b
  smul_mem' :=by intro r x b;exact Paired.smul b r

def shifted (h:Event):Submodule ℝ (Input×Input) where
  carrier:={x|∃ f:ℝ→Input,S.Local f ∧ f 0=x.1 ∧ S.rotateProbe h.2 (f h.1)=x.2}
  zero_mem':=⟨_,local_zero S,rfl,map_zero _⟩
  add_mem' :=by
    rintro x y ⟨f,a,p,r⟩ ⟨g,b,q,s⟩
    exact ⟨_,a.add b,congrArg₂ (·+·) p q,(map_add ..).trans (congrArg₂ (·+·) r s)⟩
  smul_mem':=by
    rintro c y ⟨f,a,p,r⟩
    exact ⟨_,a.smul c,congrArg (c • ·) p,(map_smul ..).trans (congrArg (c • ·) r)⟩

def reflected:=S.mirror.topologicalClosure
def moved (h:Event):=(S.shifted h).topologicalClosure

theorem TimeLimit.char_cont {S:Cell} (D:S.TimeLimit):Continuous D.char:=by
  have y:Continuous D.P.weyl:=by
    have e:LipschitzWith 2 D.P.weyl:=LipschitzWith.of_dist_le_mul fun x y=>by
      simpa using D.P.weyl_dist x y
    exact e.continuous
  exact y.comp D.A.continuous


end Cell
end UV.PhotonLimit
