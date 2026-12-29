import UV.PhotonLimitShiftTime

/-! The undressed transverse oscillator at a nonzero spatial site and real quadrature. The bare probe is independent of the damping in the matter readout. -/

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

open scoped Classical

def aerial (k:Mode) (j:Port) (v:Signal) (i:Key):ℝ:=
  if i.1=k ∧ i.2.1=j then ⟪clockBasis i.2.2,v⟫ else 0

theorem aerial_norm (k:Mode) (j:Port) (v:Signal):
    HasSum (fun i=>aerial k j v i^2) (‖v‖^2):=by
  let a:=fun (m:Mode) (l:Port) (i:Tone)=>aerial k j v (m,l,i)^2
  have h (m:Mode) (l:Port):HasSum (a m l) (if m=k ∧ l=j then ‖v‖^2 else 0):=by
    by_cases e:m=k ∧ l=j
    · simpa only [a,aerial,if_pos e] using clock_sum v
    simp [a,aerial,e]
    exact hasSum_zero
  have w (m:Mode):HasSum (fun p:Port × Tone=>a m p.1 p.2)
      (if m=k then ‖v‖^2 else 0):=by
    have b:Summable (fun p:Port × Tone=>a m p.1 p.2):=
      (summable_prod_of_nonneg (fun _=>sq_nonneg _)).mpr
        ⟨fun l=>(h m l).summable,(hasSum_fintype _).summable⟩
    apply b.hasSum_iff.mpr
    rw [b.tsum_prod,tsum_fintype]
    simp_rw [fun l=>(h m l).tsum_eq]
    by_cases e:m=k <;> simp [e]
  have u:HasSum (fun m:Mode=>if m=k then ‖v‖^2 else 0) (‖v‖^2):=hasSum_ite_eq k _
  have b:Summable (fun i=>aerial k j v i^2):=
    (summable_prod_of_nonneg (fun _=>sq_nonneg _)).mpr
      ⟨fun m=>(w m).summable,u.summable.congr fun m=>(w m).tsum_eq.symm⟩
  apply b.hasSum_iff.mpr
  rw [b.tsum_prod]
  exact (tsum_congr (fun m=>(w m).tsum_eq)).trans u.tsum_eq

def place (k:Mode) (j:Port) (v:Signal):Input:=slots (aerial_norm k j v).summable
theorem place_apply (k:Mode) (j:Port) (v:Signal) (i:Key):
    place k j v i=aerial k j v i:=rfl

def tap (k:Mode) (l:Ray) (t:ℝ):Input:=place k (ray l) (source (freq_pos S.pos k) t)

end Cell
end UV.PhotonLimit
