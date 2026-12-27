import UV.ZeroWindowSource
import UV.ZeroNormalize

/-! Reconstruction of each normalized Taylor coefficient from
two successive limits of finite matrix integrals. Both limits exist.
The order-zero vacuum is kept until the final common division. -/

noncomputable section
open MeasureTheory Filter UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks
open UV.CellSpectrum UV.WilsonCharge UV.ResumeCurvatureDistributions
open UV.HeatLinkProbe UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped Topology
namespace UV.HeatLinkMaxwell

def reflectMode (k : MeanZeroMode) : MeanZeroMode := ⟨-k.1,neg_ne_zero.mpr k.2⟩

theorem reflect_twice (k : MeanZeroMode) : reflectMode (reflectMode k) = k := by
  ext i
  simp [reflectMode]

def symmetricModes (S : Finset MeanZeroMode) := S ∪ S.image reflectMode

theorem symmetric_cofinal : Tendsto symmetricModes atTop atTop :=
  tendsto_atTop_mono (fun _ => Finset.subset_union_left) tendsto_id

theorem symmetric_mem {S : Finset MeanZeroMode} {k : MeanZeroMode}
    (h : k ∈ symmetricModes S) : reflectMode k ∈ symmetricModes S := by
  rcases Finset.mem_union.mp h with hk|hk
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk)
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    rw [reflect_twice]
    exact Finset.mem_union_left _ hj

abbrev Windows := Finset TorusMode → Finset MeanZeroMode → ℂ

def exhaust (f : Windows) := limUnder atTop (fun q => limUnder atTop (f q))

variable {I : Type} [DecidableEq I] (d : HilbertBasis I ℂ (ChiralSpace periodBasis))
    {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (s : ℝ) {n : ℕ}
    (v w : Fin n → SpinSpace periodBasis) (φ : Fin 4 → SchwartzTest) (k : ℕ) (t : ℂ)

def matrixWindow (m : ℝ) (l : ℕ) : Windows := fun q S =>
  sectionMean ha s m v w φ k t l (spinBox q) (truncate (symmetricModes S))

theorem matrix_exhaustion (l : ℕ) :
    exhaust (matrixWindow ha s v w φ k t m l) =
      response (electricNumerator ha s v w φ k t d hm) l := by
  have hi (q) : limUnder atTop (matrixWindow ha s v w φ k t m l q) =
      sectionMean ha s m v w φ k t l (spinBox q) id :=
    ((transverse_exhaustion ha s m v w (spinBox q) l φ k t).comp symmetric_cofinal).limUnder_eq
  unfold exhaust
  simp_rw [hi]
  exact ((charged_exhaustion ha s v w φ k t l d hm).comp spin_exhaust).limUnder_eq

theorem electric_partition :
    electricNumerator ha s (n:=0) Fin.elim0 Fin.elim0 φ 0 0 d hm =
      fun e => (fixedPartition d ha s e m : ℂ) := by
  funext e
  simp only [electricNumerator,insertion,pow_zero,zero_mul,Complex.exp_zero,mul_one,
    fixedMinor,openMinor,Matrix.det_isEmpty,fixedPartition,integral_complex_ofReal]

theorem electric_division (l : ℕ) :
    response (fun e => iteratedDeriv k (fixedSource d ha hm s e v w φ) t) l =
      divideSeries (response (electricNumerator ha s v w φ k t d hm))
        (response (fun e => (fixedPartition d ha s e m : ℂ))) l := by
  have hn (e) : (fixedPartition d ha s e m : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (fixed_partition d ha hm s e).2.1).ne'
  have he : (fun e => iteratedDeriv k (fixedSource d ha hm s e v w φ) t *
      (fixedPartition d ha s e m : ℂ)) = electricNumerator ha s v w φ k t d hm := by
    funext e
    rw [(fixed_source_entire d ha hm s e v w φ).2 k]
    simp only [marked,fixedCoefficient,insertion,electricNumerator,div_mul_eq_mul_div,
      integral_div,mul_assoc,div_mul_cancel₀ _ (hn e)]
  rw [charge_division (mixed_charge_smooth d ha hm s v w φ k t)
    (partition_jets d ha s m).1 (hn 0),he]

theorem normalized_windows (l : ℕ) :
    response (fun e => iteratedDeriv k (fixedSource d ha hm s e v w φ) t) l =
      divideSeries (fun r => exhaust (matrixWindow ha s v w φ k t m r))
        (fun r => exhaust (matrixWindow ha s (n:=0) Fin.elim0 Fin.elim0 φ 0 0 m r)) l := by
  simp_rw [matrix_exhaustion d ha hm,electric_partition d ha hm]
  exact electric_division d ha hm s v w φ k t l

end UV.HeatLinkMaxwell