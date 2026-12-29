import UV.LocalNormalLayout

/-! The connected expansion after free Wick contraction. Arbitrary permutations of charged endpoints and arbitrary families of two-ended lines are allowed, so restrictions from the valence and spin rules only discard terms. The constants include Wick signs, spin entries and Taylor coefficients. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
variable {n:ℕ}
local notation "V" => Fin (n+1)
local notation "Rel" => (Fin n→S)

open scoped Classical

inductive Diagram (n:ℕ)
  | onsite (σ:Equiv.Perm (Fin (n+1))) (W:Network.WickHop n)
  | mixed {m:ℕ} (s t:Fin m→Fin (n+1)) (w:Fin m→Wick)
      (k:Fin (n+1)→ℕ) (b:Fin (n+1)→ℂ)

namespace Diagram
variable (P:Depth) (F:NormalField)
local notation "Z" => ((Fin (n+1)→ℝ) × (Fin n→S))

def term: Diagram n→Z→ℂ
 | .onsite σ W=>(Layout.graph id σ).cycles P W F
 | .mixed s t w k b=>(Layout.graph s t).joint P w k b F

theorem every (T:ℝ) (G:Diagram n):Extends (times T (n+1)) (term P F G):=by
  cases G with
  | onsite σ W=>exact (Layout.graph id σ).cycles_extensive P W F T (fun _=>rfl)
  | mixed s t w k b=>exact (Layout.graph s t).joint_extensive P w k b F T

theorem order (T:ℝ) {I:Type} (s:Finset I) (G:I→Diagram n) (c:I→ℂ):
    Extends (times T (n+1)) (fun z=>∑ i∈s,c i*term P F (G i) z):=by
  exact extensive _ (integrable_finset_sum _ (fun i _=>((every P F T (G i)).1.const_mul _)))

end Diagram
end UV.LocalNormal
