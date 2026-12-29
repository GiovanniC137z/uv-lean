import UV.LocalNormalHopping

/-! All finite hopping orders at zero electric charge. Vertices are ordered by insertion time and the spatial onsite deltas have been integrated. A charged cycle may have any length and the covariance across cycles is retained. -/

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
variable {I:Type}
namespace Network
variable (G:Network n (n+1) I)
local notation "Y" => Sample (Fin (n+1))
local notation "Sl" => (Fin (n+1)→ℝ)
local notation "Z" => ((Fin (n+1)→ℝ) × (Fin n→S))
variable [LinearOrder I] [Fintype I] (P:Depth) (W:WickHop n)

def cycles (F:NormalField) (z:Z):ℂ:=groups G.tag (G.hop P W) id
  (fun x i=>(1/2:ℝ) • (anchor x i+anchor x (G.dst i))) F z

theorem cycles_extensive (F:NormalField) (T:ℝ) (a:∀ i,G.src i=i):
    Extends (times T (n+1)) (G.cycles P W F):=by
  have m:G.middle=(fun x i=>(1/2:ℝ) • (anchor x i+anchor x (G.dst i))):=funext fun x=>
    funext (G.middle_exact a x)
  unfold cycles
  rw [←m]
  apply extensive
  refine G.rooted F G.tag (G.hop_m P W) measurable_id G.middle_m
    (G.heavy_tame P W) ?_ _ (G.factor_hop P W) _ (fun x=>norm_nonneg (G.shift x))
    G.middle_le (by positivity:0≤(2:ℝ)^(4*n)) ?_
  · intro i z x y e
    rw [heavy,e i rfl,heavy]
  intro z
  simp only [Complex.norm_real,Real.norm_of_nonneg (weight_pos _ (norm_nonneg _)).le]
  exact G.payment z.2

end Network
end UV.LocalNormal
