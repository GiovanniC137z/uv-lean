import UV.ZeroKuboLink

/-! The exact winding mark has a volume independent integrated square after subtracting the periodic root gauge. Its constant term is paid for by the first nonzero Maxwell mode. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


variable {R U : ℝ} {hr : 0<R} {B : Connection (frame hr)} (hB : Controlled B U)

theorem offset_point (B : Connection (frame hr)) (o d z y : V) :
    offset R B.A o d z y ^2 ≤ ‖miss R d z‖^2*‖B.A (y+o)‖^2 := by
  rw [←mul_pow,←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ..) 2

include hB
theorem offset_price (o d z : V) :
    Integrable (fun y => offset R B.A o d z y^2) (cellVolume (frame hr)) ∧
    (∫ y,offset R B.A o d z y^2 ∂cellVolume (frame hr)) ≤ ‖z‖^2*((‖d‖+‖z‖)^2*U) := by
  have hi := (base_int B o).const_mul (‖miss R d z‖^2)
  have hc := B.ha
  have hg : Integrable (fun y => offset R B.A o d z y^2) (cellVolume (frame hr)) :=
    hi.mono' (by unfold offset;fun_prop)
      (ae_of_all _ fun y => (Real.norm_of_nonneg (sq_nonneg _)).le.trans (offset_point ..))
  refine ⟨hg,(integral_mono hg hi (offset_point B o d z)).trans ?_⟩
  rw [integral_const_mul]
  apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (miss_norm hr d z) 2)
    (control_at hB o) (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).trans_eq
  field_simp

theorem mark_price (o x u : V) (v : Net (frame hr)) :
    let z := path x u v
    let f := fun y => link R B.A o x u z y ^2
    Integrable f (cellVolume (frame hr)) ∧
      (∫ y,f y ∂cellVolume (frame hr))≤
        8*U*(‖z‖^2*sep (frame hr) o x^2+‖z‖^4) := by
  intro z f
  obtain ⟨w,hw⟩ := short (frame hr) o x
  let d := path o x w
  let α := residual B.A o d z
  let β := offset R B.A o d z
  obtain ⟨h₁,h₂⟩ := residual_price hB o d z
  obtain ⟨h₃,h₄⟩ := offset_price hB o d z
  have h (y) : f y≤ 2*(α y^2+β y^2) := by
    unfold f z
    rw [link_formula B o x u y w v]
    change (α y+β y)^2 ≤ _
    nlinarith [sq_nonneg (α y-β y)]
  have hi := (h₁.add h₃).const_mul 2
  have hf : Integrable f (cellVolume (frame hr)) :=
    hi.mono' ((link_cont B o x u z).pow 2).aestronglyMeasurable
      (ae_of_all _ fun y => (Real.norm_of_nonneg (sq_nonneg _)).le.trans (h y))
  refine ⟨hf,(integral_mono hf hi h).trans ?_⟩
  simp only [Pi.add_def,integral_const_mul,integral_add h₁ h₃]
  rw [hw]
  change _ ≤ 8*U*(‖z‖^2*‖d‖^2+‖z‖^4)
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg ‖z‖) hB.nonneg)
    (sq_nonneg (‖d‖-‖z‖))]

end UV.SlabPhoton.Periodic
