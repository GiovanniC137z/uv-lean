import UV.MagneticConversionClusterBlock

/-! Only the total signed momentum of a block couples to its common center. The local Gaussian contraction depends on relative centers alone. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]
open UV.SectorPlane
local notation "S" => Spatial
open UV.MovingGauss

def Leg.oriented (L:Leg) (p:S):S:=if L.adj then -p else p

theorem Leg.shift_factor (L:Leg) (p c x:S):
    L.factor p (c+x)=osc (L.oriented p) c*L.factor p x:=by
  unfold factor oriented osc
  rw [inner_add_right,phase_add]
  by_cases a:L.adj=true
  · simp only [if_pos a,inner_neg_left,map_mul,mul_assoc]
    have b (r:ℝ):conj (phase r)=phase (-r):=by
      simp [phase,←Complex.exp_conj]
    rw [b]
  simp only [if_neg a,mul_assoc]

omit [DecidableEq ι] in
theorem phase_sum (p:ι→S) (c:S):(∏ i,osc (p i) c)=osc (∑ i,p i) c:=by
  simp only [osc,phase,sum_inner,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]

namespace Block
variable (B:Block) (P:Depth) (F:Field)
def total (p:B.Slot→S):S:=∑ j:B.Slot,(B.slot j).oriented (p j)

def atCenter (t:B.Site→ℝ) (p:B.Slot→S) (c:S) (x:B.Pos):ℂ:=
  (∏ j:B.Slot,(B.slot j).factor (p j) (c+anchor x j.1))*
    fieldLinks F t (fun i=>c+anchor x i) (fun i=>B.vertex P i p)

theorem translated (t:B.Site→ℝ) (p:B.Slot→S) (c:S) (x:B.Pos):
    B.atCenter P F t p c x=osc (B.total p) c*B.kernel P F t p x:=by
  have e:F.cov t (fun i=>c+anchor x i)=F.cov t (anchor x):=by
    ext i j
    simp [Field.cov]
  simp only [atCenter,Leg.shift_factor,Finset.prod_mul_distrib,phase_sum,fieldLinks,e,kernel,
    total,phaseProduct,mul_assoc]

theorem on_constraint (t:B.Site→ℝ) (p:B.Slot→S) (h:B.total p=0) (c:S) (x:B.Pos):
    B.atCenter P F t p c x=B.kernel P F t p x:=by
  rw [B.translated,h]
  simp [osc]
end Block


end Cluster
end UV.Conversion
