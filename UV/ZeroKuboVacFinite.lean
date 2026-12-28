import UV.ZeroKuboVacPanels
import UV.ZeroKuboVacCurvature

/-! Transfer the exact second-difference estimate to centered covariances on every cylinder contained in the projection. The convexity condition is used only for the upper bound. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


open scoped Classical
variable {d : Panel} {t : Finset Key} (ht : t ⊆ window d)
    {m σ g R a C : ℝ} (hr : 0<R) (ha : 0<a) (hs : 0<σ)
    (hg : 2*|g|<m) (hR : 1≤R) (hC : 0≤C) (hb : (∑' k,price m σ g R k)≤C)
    (L q : ℝ) (u : Sample)

def smaller (d : Panel) (t : Finset Key) (u : Sample) : Coords d.1 d.2 :=
  fun i => if embed d.1 d.2 i ∈ t then u (embed d.1 d.2 i) else 0

def logProj (hr : 0<R) (m σ g a L q : ℝ) (n : ℕ) (x : Sample) :=
  projectionLog hr m σ g a L q (cut (panels n) x)
def weightProj (hr : 0<R) (m σ g a L q : ℝ) (n : ℕ) (x : Sample) :=
  Real.exp (logProj hr m σ g a L q n x)

include ht in
theorem retain (v : Sample) :
    (∑ i : Board d.1 d.2, if embed d.1 d.2 i∈t then v (embed d.1 d.2 i) else 0) =
      ∑ i∈t,v i := by
  let f := fun i => if i∈t then v i else 0
  have h : (∑ i∈window d,f i)=∑ i∈t,f i :=
    (Finset.sum_subset ht (fun i _ hi => if_neg hi)).symm
  rw [window,Finset.sum_map] at h
  exact h.trans (Finset.sum_congr rfl fun i hi => if_pos hi)

include ht in
theorem retain_power : power (smaller d t u)=SlabPhoton.cost t u := by
  simpa only [smaller,power,ite_pow,zero_pow (show 2≠0 by decide),SlabPhoton.cost]
    using retain ht (fun i => u i^2)

include ht in
theorem retain_read (x : Sample) :
    pairing (smaller d t u) (cut d x)=cylinder t u x := by
  simpa only [pairing,smaller,cut,ite_mul,zero_mul,cylinder]
    using retain ht (fun i => u i*x i)

include ha hs hg hR hC hb in
theorem gaussian_cut (t : Finset Key) (n : ℕ) (hc : t ⊆ trunc n) :
    Between (52192*C*q^2) (SlabPhoton.cost t u)
      (variance (white Key) (weightProj hr m σ g a L q n) (cylinder t u)) := by
  have h := finite_comparison (cut_law (panels n)) (projected_cont hr hs hg hR L q a)
    ⟨_,fun x => (le_abs_self _).trans (projected_bound hr hs hg hR L q x a)⟩
    (by positivity : 0≤52192*C*q^2) (fun x y => curvature hr ha hs hg hR L q x y hb)
    (smaller (panels n) t u)
  change t ⊆ window (panels n) at hc
  simp_rw [retain_power hc u,retain_read hc u] at h
  exact h

end UV.SlabPhoton.Vacuum
