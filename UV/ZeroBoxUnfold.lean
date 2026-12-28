import UV.ZeroBoxTiling
import UV.ZeroBoxLattice
import UV.ContinueTwoBandGradedFourierLink

/-! Attach transport to every lifted displacement before summing the images. Only the external Fourier character is periodic. In particular a Wilson line along a displacement which winds around the torus cannot be replaced by the shortest segment. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open scoped RealInnerProductSpace SchwartzMap
variable {d : ℝ} (hd : 0<d)

def period (d : ℝ) := 2*Real.pi/d

include hd

theorem lifted_series {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    {f : Spatial → D} (hf : Integrable f) :
    HasSum (fun k => ∫ y,f (y+node d k) ∂tileMass d) (∫ x,f x) := by
  classical
  let D := fun k : Mode => index d ⁻¹' {k}
  have hD (k) : MeasurableSet (D k) := index_meas d (measurableSet_singleton k)
  have hall : ⋃ k,D k = univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨index d x,rfl⟩
  have hdis : Pairwise (fun i j => Disjoint (D i) (D j)) :=
    fun _ _ hne => Set.disjoint_left.mpr fun _ hi hj => hne (hi.symm.trans hj)
  have hpre (k : Mode) : (fun x : Spatial => x+node d k) ⁻¹' (D k) = tile d := by
    ext x
    change index d (x+node d k)=k ↔ index d x=0
    rw [index_cell hd,index_cell hd]
    apply forall_congr'
    intro j
    change x j + d*(k j:ℝ) ∈ Ico _ _ ↔ _
    simp only [Pi.zero_apply,Int.cast_zero,mul_zero,zero_add,mul_one,mem_Ico]
    constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith
  have hs := hasSum_integral_iUnion hD hdis hf.integrableOn
  rw [hall,setIntegral_univ] at hs
  apply hs.congr_fun
  intro k
  have he := (measurePreserving_add_right volume (node d k)).setIntegral_preimage_emb
    (Homeomorph.addRight _).measurableEmbedding f (D k)
  rwa [hpre k] at he

theorem grid_character {p : Spatial} (h : Grid d p) (y : Spatial) (j : Mode) :
    twoBandDisplacementWave p (y+node (period d) j) = twoBandDisplacementWave p y := by
  choose k hk using h
  have he : ⟪node (period d) j,p⟫ = ((∑ i,j i*k i:ℤ):ℝ)*(2*Real.pi) := by
    rw [PiLp.inner_apply,Int.cast_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [RCLike.inner_apply,conj_trivial,hk,Int.cast_mul]
    change (d*(k i:ℝ))*(period d*(j i:ℝ)) = _
    unfold period
    field_simp
  rw [twoBandDisplacementWave,twoBandDisplacementWave,inner_add_left,he,
    Complex.ofReal_add,add_mul,Complex.exp_add]
  have hh : Complex.exp ((((↑(∑ i,j i*k i:ℤ):ℝ)*(2*Real.pi):ℝ):ℂ)*Complex.I)=1 := by
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨∑ i,j i*k i,?_⟩
    push_cast
    ring
  rw [hh,mul_one]

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]
  [SecondCountableTopology D]

theorem periodized_contact (f : 𝓢(Spatial,D)) {n : ℕ} (u : Fin n → UnitVector Spatial)
    (b : Spatial) (q : Fin n → Spatial) {k : Spatial} (hk : Grid d (k+b)) :
    HasSum (fun j : Mode => ∫ y : Spatial,
        (twoBandDisplacementWave (k+b) y *
          twoBandLinkVariations (List.ofFn (fun i =>
            twoBandLineMode (u i) (q i) (y+node (period d) j))) 0) •
          gradedDisplacementKernel f (y+node (period d) j) ∂tileMass (period d))
      (gradedWilsonMark f u b q k) := by
  have hp : 0<period d := by unfold period; positivity
  obtain ⟨h,he⟩ := graded_fourier_wilson_contact f u b q k
  rw [←he]
  apply (lifted_series hp h).congr_fun
  intro j
  simp only [gradedFourierWilsonKernel,grid_character hd hk]

end UV.BoxLimit