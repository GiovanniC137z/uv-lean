import UV.PairDiracComplete
import UV.PairDiracSew

/-! Testing an open component between two square-integrable wave
packets. The shift from row to column uses the total original
transfer at that vertex. The bound is uniform in that shift. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {ι : Type} (S : Finset ι) (f g : Momentum → ℂ)

def PacketTest (f : Momentum → ℂ) :=
  Measurable f ∧ Integrable (fun p => ‖f p‖^2)

def offsetAt (x : Data ι) := ∑ i∈S,transfers x i
def endpointPair (x : Data ι) (p : Momentum) := f p * g (p+offsetAt S x)

theorem test_bound (hf : PacketTest f) (hg : PacketTest g) :
    Bound volume (endpointPair S f g) := by
  have hc : Measurable (offsetAt S) := by
    unfold offsetAt transfers lengthAt direction
    fun_prop
  have he : Measurable (Function.uncurry (endpointPair S f g)) :=
    (hf.1.comp measurable_snd).mul (hg.1.comp (measurable_snd.add (hc.comp measurable_fst)))
  refine ⟨he,(∫ p,‖f p‖^2)+(∫ p,‖g p‖^2),add_nonneg
    (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _),fun x => ?_⟩
  have hi := hg.2.comp_add_right (offsetAt S x)
  have hj := hf.2.add hi
  have hb (p) : ‖endpointPair S f g x p‖ ≤ ‖f p‖^2+‖g (p+offsetAt S x)‖^2 := by
    rw [endpointPair,norm_mul]
    nlinarith [sq_nonneg (‖f p‖-‖g (p+offsetAt S x)‖),sq_nonneg ‖f p‖,
      sq_nonneg ‖g (p+offsetAt S x)‖]
  have hit := hj.mono' (he.comp ((show Measurable (fun _ : Momentum => x) from measurable_const).prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ hb)
  refine ⟨hit,(integral_mono hit.norm hj hb).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hf.2 hi,integral_add_right_eq_self (fun p => ‖g p‖^2)]

def testMeasure (s : Bool) : Measure Momentum :=
  if s then Measure.dirac 0 else volume

instance testSigma (s : Bool) : SigmaFinite (testMeasure s) := by
  cases s
  · exact inferInstanceAs (SigmaFinite (volume (α:=Momentum)))
  · exact inferInstanceAs (SigmaFinite (Measure.dirac (0:Momentum)))

def testFactor (s : Bool) (x : Data ι) (p : Momentum) :=
  if s then 1 else endpointPair S f g x p

theorem each_test (s : Bool) (ht : s=false → PacketTest f ∧ PacketTest g) :
    Bound (testMeasure s) (testFactor S f g s) := by
  cases s
  · exact test_bound S f g (ht rfl).1 (ht rfl).2
  · refine ⟨measurable_const,1,zero_le_one,fun x => ?_⟩
    simp [testFactor,testMeasure]
    exact integrable_const (1:ℂ)

end UV.PairPlane.Diagonal
