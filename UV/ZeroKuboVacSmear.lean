import UV.ZeroKuboVacTransverse
import UV.ZeroKuboIsonormal

/-! Identify the actual tested potential. Integrate the unsampled projected field in the physical cell and along the full carrier line, then pass to the Gaussian Hilbert-space limit. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {s : Finset Mode} {n : Finset Tone} {R : ℝ} (hr : 0<R)
    (Y : Coords s n) {F : FieldTest} (hc : ∀ t,Continuous (F t))
    (hf : Admissible R (spectrum R F))

def pairingField (hr : 0<R) (Y : Coords s n) (F : FieldTest) :=
  ∫ t, ∫ x,A hr 0 Y (t,x) (F t x) ∂box R

theorem test_coordinate (f : Test) (i : s) :
    (∑ j : Port,∑ l : n,Y (i,j,l)*coefficients hr f (i.val,j,l.val)) =
      ∑ d,⟪signal Y i (ray d),smearing (freq_pos hr i) (f i d)⟫ := by
  rw [port_sum]
  simp only [no_scalar_test,mul_zero,Finset.sum_const_zero,zero_add]
  apply Finset.sum_congr rfl
  intro d _
  rw [signal,sum_inner]
  simp only [real_inner_smul_left]
  rfl

theorem test_board (f : Test) :
    (∑ i : Board s n,Y i * coefficients hr f (embed s n i)) =
      ∑ i : s, ∑ d,⟪signal Y i (ray d),smearing (freq_pos hr i) (f i d)⟫ := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => rw [Fintype.sum_prod_type]
  exact test_coordinate hr Y f i

include hc hf in
theorem tested_field :
    pairingField hr Y F=∑ i : Board s n,Y i * coefficients hr (spectrum R F) (embed s n i) := by
  have hi (i : s) (d : Ray) := component_int (freq_pos hr i)
    (hf.integrable i d) (signal Y i (ray d))
  unfold pairingField
  simp_rw [spatial_read hc,response]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun d _ => hi i d),test_board]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun d _ => hi i d)]
  exact Finset.sum_congr rfl fun d _ =>
    (smearing_inner (freq_pos hr i) (hf.integrable i d) (signal Y i (ray d))).symm

def panelField (hr : 0<R) (F : FieldTest) (j : ℕ) :=
  ∑ i∈trunc j,summand canonical (coefficients hr (spectrum R F)) i
def tested (hr : 0<R) (F : FieldTest) :=
  isonormal canonical (coefficients hr (spectrum R F))

include hc hf in
theorem panel_identification (j : ℕ) :
    (panelField hr F j : Sample → ℝ) =ᵐ[white Key]
      fun x => pairingField hr (cut (panels j) x) F := by
  apply (partial_ae canonical _ (trunc j)).trans
  apply ae_of_all
  intro x
  dsimp only
  rw [tested_field hr _ hc hf,cylinder,trunc,window,Finset.sum_map]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

include hf in
theorem tested_limit : Tendsto (panelField hr F) atTop (𝓝 (tested hr F)) :=
  (summand_summable canonical _ (maxwell_sum hr hf).summable).hasSum.comp trunc_limit

end UV.SlabPhoton.Vacuum
