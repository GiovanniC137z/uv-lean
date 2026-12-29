import UV.PhotonLimitSplitSpan

/-! A single linear test on the original white noise and its three coupled copies on the cut space. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
namespace Join

abbrev Deck:=Mode→Port→Pack
abbrev Triple:=Sample × Sample × Sample
abbrev noise:Measure Triple:=(white Key).prod ((white Key).prod (white Key))

def coord (v:Deck) (f:Pack→Signal) (i:Key):ℝ:=
  ⟪clockBasis i.2.2,f (v i.1 i.2.1)⟫
def root (w:Pack):=w.1
def hub (w:Pack):=w.2.1
def lhs (w:Pack):=w.2.2.1
def rhs (w:Pack):=w.2.2.2

structure Fits {R:ℝ} (hr:0<R) (c:ℝ) (v:Deck) (u:Input):Prop where
  mem:∀ k j,v k j∈room (freq_pos hr k) c j.2
  old:∀ i,u i=coord v root i

variable {R:ℝ} {hr:0<R} {c:ℝ} {v w:Deck} {u t:Input}
theorem Fits.add (a:Fits hr c v u) (b:Fits hr c w t):Fits hr c (v+w) (u+t) where
  mem k j:=(room _ _ _).add_mem (a.mem k j) (b.mem k j)
  old i:=by
    change u i+t i=_
    rw [a.old,b.old]
    simp only [coord,root,Pi.add_apply,Prod.fst_add,inner_add_right]

theorem Fits.smul (a:Fits hr c v u) (r:ℝ):Fits hr c (r • v) (r • u) where
  mem k j:=(room _ _ _).smul_mem r (a.mem k j)
  old i:=by
    change r*u i=_
    rw [a.old]
    simp only [coord,root,Pi.smul_apply,Prod.smul_fst,real_inner_smul_right]

def spread (v:Deck) (i:Key):=coord v hub i^2+coord v lhs i^2+coord v rhs i^2
theorem spread_nn (v:Deck) (i:Key):0≤spread v i:=by unfold spread;positivity

theorem Fits.port (a:Fits hr c v u) (k:Mode) (j:Port):
    HasSum (fun i=>spread v (k,j,i)) (‖root (v k j)‖^2):=by
  rw [root,room_sq _ _ _ _ (a.mem k j)]
  exact ((clock_sum (hub (v k j))).add (clock_sum (lhs (v k j)))).add (clock_sum (rhs (v k j)))

end Join
end UV.PhotonLimit
