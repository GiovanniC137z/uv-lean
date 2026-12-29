import UV.PhotonLimitBoxRandom

/-! The finite members of the approximating system are the original normalized neutral laws. For each fixed spatial box the sequence of physical time lengths is independent of all observables. -/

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
open Parameters Mesh
namespace Family
variable {P:Parameters} {C q:ℝ} (G:Family P C q)

set_option synthInstance.maxHeartbeats 120000
open Tempered Testing


theorem box_estimate (n:ℕ) (L:ℝ):
    Maxwell ((G.S n).W L).law (δ C q) ((G.S n).photon L):=by
  have h (R:ℝ) (b:1≤R):Maxwell ((P.boxAt q R b).W L).law (δ C q) ((P.boxAt q R b).photon L):=
    (estimates (R:=R) (zero_lt_one.trans_le b) P.ha P.hs P.hg b L q G.bound.1 (G.bound.2 R b) G.small).1
  rw [G.system n]
  exact h _ _

abbrev slabLaw (n j:ℕ):=((G.S n).W ((G.D n).T j)).law
def slabTest (n j:ℕ) (f:Tests):=(G.S n).photon ((G.D n).T j) (packed (G.S n) f)
def middle (n:ℕ) (f:Tests):=(G.D n).A (packed (G.S n) f)
def finalField (f:Tests):=G.potential f plain

theorem first_tracks (n:ℕ) (f:Tests):
    Tracks (D:=G.slabLaw n) (fun j=>G.slabTest n j f) (G.middle n f):=(G.D n).matchesAll _
theorem second_tracks (f:Tests):
    Tracks (D:=fun n=>(G.D n).P) (fun n=>G.middle n f) (G.finalField f):=by
  have t:=(G.wire_match f plain).tracks
  simp only [wire_packed] at t
  exact t

structure Process where
  finite:∀ n j,Reading (G.slabLaw n j) (G.slabTest n j) (δ C q)
  box:∀ n,Reading (G.D n).P (G.middle n) (δ C q)
  bulk:Reading G.law G.finalField (δ C q)
theorem process:Nonempty G.Process:=by
  have a (n j:ℕ):Nonempty (Reading (G.slabLaw n j) (G.slabTest n j) (δ C q)):=
    finite_reading (G.S n) _ (G.box_estimate n _) G.small
  have b (n:ℕ):Nonempty (Reading (G.D n).P (G.middle n) (δ C q)):=
    finite_reading (G.S n) (G.D n).A.toLinearMap (G.cmp n) G.small
  exact ⟨⟨fun n j=>Classical.choice (a n j),fun n=>Classical.choice (b n),
    Classical.choice G.limiting⟩⟩

end Family
end Cell
end UV.PhotonLimit
