import UV.ZeroKuboIsonormal
import UV.ZeroKuboVacRowCost
import UV.ZeroKuboVacGreen
import UV.ZeroKuboVacPanels

/-! The Maxwell quadratic form in real Fourier coordinates. Each test consumes only transverse ports. The two real quadratures at each signed momentum use the unsampled full-line kernel. Summability is the finite-free-variance condition. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


abbrev Test := Mode → Ray → ℝ → ℝ

def modeForm (R : ℝ) (f : Test) (k : Mode) := ∑ d,quadratic (freq R k) (f k d)
def maxwell (R : ℝ) (f : Test) := ∑' k,modeForm R f k
structure Admissible (R : ℝ) (f : Test) : Prop where
  integrable : ∀ k d,Integrable (f k d)
  finite : Summable (modeForm R f)

variable {R : ℝ} (hr : 0<R) {f : Test}
def probeSource (hr : 0<R) (f : Test) (k : Mode) (j : Port) : Signal :=
  match j.2 with
  | none => 0
  | some l => smearing (freq_pos hr k) (f k (j.1,l))
def coefficients (hr : 0<R) (f : Test) (i : Key) :=
  ⟪clockBasis i.2.2,probeSource hr f i.1 i.2.1⟫

theorem no_scalar_test (f : Test) (k : Mode) (r : Bool) (j : Tone) :
    coefficients hr f (k,scalar r,j)=0 := by
  simp [coefficients,probeSource,scalar]

theorem slot_price (f : Test) (k : Mode) :
    HasSum (fun i : Port × Tone => coefficients hr f (k,i)^2)
      (∑ j, ‖probeSource hr f k j‖^2) := by
  have ht (j : Port) := clock_sum (probeSource hr f k j)
  have hs : Summable (fun i : Port × Tone => coefficients hr f (k,i)^2) :=
    (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
      ⟨fun j => (ht j).summable,(hasSum_fintype _).summable⟩
  apply hs.hasSum_iff.mpr
  rw [hs.tsum_prod,tsum_fintype]
  exact Finset.sum_congr rfl fun j _ => (ht j).tsum_eq

variable (hf : Admissible R f)
include hf
theorem slot_form (k : Mode) :
    (∑ j, ‖probeSource hr f k j‖^2)=modeForm R f k := by
  rw [port_sum]
  simp only [scalar,ray,probeSource,norm_zero,zero_pow (show 2≠0 by decide),
    Finset.sum_const_zero,zero_add,modeForm]
  exact Finset.sum_congr rfl fun j _ => green_norm (freq_pos hr k) (hf.integrable k j)

theorem maxwell_sum :
    HasSum (fun i => coefficients hr f i^2) (maxwell R f) := by
  have he (k : Mode) :
      (∑' i : Port × Tone,coefficients hr f (k,i)^2)=modeForm R f k :=
    (slot_price hr f k).tsum_eq.trans (slot_form hr hf k)
  have hs : Summable (fun i => coefficients hr f i^2) :=
    (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
      ⟨fun k => (slot_price hr f k).summable,hf.finite.congr fun k => (he k).symm⟩
  apply hs.hasSum_iff.mpr
  rw [hs.tsum_prod]
  exact tsum_congr he

theorem unsampled :
    ‖isonormal canonical (coefficients hr f)‖^2=maxwell R f :=
  (isonormal_sq canonical _ (maxwell_sum hr hf).summable).trans (maxwell_sum hr hf).tsum_eq

end UV.SlabPhoton.Vacuum
