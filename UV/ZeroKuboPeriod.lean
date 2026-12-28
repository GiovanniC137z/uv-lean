import UV.ZeroKuboPacking
import UV.HeatLinkMaxwellField
import UV.RelativeChordFrame

/-! The square physical torus has period 2πR and zero-mean frequencies k/R in the locked orthonormal frame. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace

open Real UV.RelativeSoft
def frame {R : ℝ} (hr : 0<R) : Frame :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.unitsSMul
    (fun _ => Units.mk0 (2*π*R) (by positivity))

def physical {R : ℝ} (hr : 0<R) := ChordFrame.ofBasis (frame hr)
theorem physical_frame {R : ℝ} (hr : 0<R) : (physical hr).basis=frame hr := rfl

variable {R : ℝ} (hr : 0<R)
theorem frame_axis (i j : Fin 4) : frame hr i j=if j=i then (2*π*R) else 0 := by
  by_cases h : j=i <;> simp [frame,Module.Basis.unitsSMul_apply,Units.smul_def,
    EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply,h]

theorem grid (w : Net (frame hr)) (j : Fin 4) :
    ∃ n : ℤ,(w:V) j = n*(2*π*R) := by
  have hh (x : V) (hx : x ∈ Net (frame hr)) : ∃ n : ℤ,x j = n*(2*π*R) := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      rw [frame_axis]
      split
      · exact ⟨1,by simp⟩
      · exact ⟨0,by simp⟩
    | zero => exact ⟨0,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨n,hn⟩ := hx
      obtain ⟨m,hm⟩ := hy
      exact ⟨n+m,by rw [PiLp.add_apply,hn,hm,Int.cast_add,add_mul]⟩
    | smul n x _ hx =>
      obtain ⟨m,hm⟩ := hx
      exact ⟨n*m,by rw [PiLp.smul_apply,zsmul_eq_mul,hm,Int.cast_mul,←mul_assoc (n:ℝ)]⟩
  exact hh w w.property

theorem period_gap (h : 1≤R) : Spaced (frame hr) := by
  intro w hw
  obtain ⟨j,hj⟩ : ∃ j : Fin 4, (w:V) j ≠ 0 := by
    by_contra! he
    apply hw
    ext i
    exact he i
  obtain ⟨n,hn⟩ := grid hr w j
  have hu : 1 ≤ |(n:ℝ)| := by
    have hne : n≠0 := by intro he; apply hj; simp [hn,he]
    exact_mod_cast Int.one_le_abs hne
  apply le_trans _ (PiLp.norm_apply_le (w:V) j)
  rw [Real.norm_eq_abs,hn,abs_mul,abs_of_pos (by positivity : 0<2*π*R)]
  exact (show (2:ℝ)≤2*π*R by nlinarith [Real.pi_gt_three]).trans
    (le_mul_of_one_le_left (by positivity) hu)

theorem grid_vector (j : Fin 4) : (frame hr j)∈Net (frame hr) :=
  Submodule.subset_span (mem_range_self j)

end UV.SlabPhoton.Periodic
