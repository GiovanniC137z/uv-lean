import UV.OpticalEndpointCircleNoise
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! An orthogonal decomposition of every finite covariance matrix gives equality of the actual laws on a path space. The second realization uses two independent noises. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real UV.OpticalPairVolume

set_option maxHeartbeats 1600000

open ProbabilityTheory
namespace CircleClock

open Matrix

theorem characteristic {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι→V) (t : ι→ℝ) :
    (∫ z, Complex.exp ((t ⬝ᵥ (z ∘ u) : ℝ) * Complex.I) ∂noise) =
    Complex.exp (-((t ⬝ᵥ ((fun i j => inner ℝ (u i) (u j) : Matrix ι ι ℝ) *ᵥ t):ℝ):ℂ)/2) := by
  have h := MarkedPhoton.projectionLaw_characteristic _ (Q.pos u) t
  change MarkedPhoton.photonCharacteristic (Q.law u) t = _ at h
  erw [←osPositiveGaussian_projection Q noise cylindrical u,MarkedPhoton.photonCharacteristic,
    integral_map ((measurable_pi_lambda _ fun i=>measurable_pi_apply (u i)).aemeasurable :
      AEMeasurable (fun z : Noise => z ∘ u) noise) (by fun_prop)] at h
  exact h

theorem sum_projection {ι : Type} [Fintype ι] [DecidableEq ι] (u a b : ι→V)
    (h : ∀ i j,inner ℝ (u i) (u j)=inner ℝ (a i) (a j)+inner ℝ (b i) (b j)) :
    (noise.prod noise).map (fun z => (z.1 ∘ a)+(z.2 ∘ b))=noise.map (fun z=>z ∘ u) := by
  rw [osPositiveGaussian_projection Q noise cylindrical]
  refine MarkedPhoton.gaussian_projection_law_eq _ _ _ ?_
  intro t
  have m : Measurable (fun z : Noise × Noise => (z.1 ∘ a)+(z.2 ∘ b)) :=
    measurable_pi_lambda _ fun i=> ((measurable_pi_apply (a i)).comp measurable_fst).add
      ((measurable_pi_apply (b i)).comp measurable_snd)
  let gram (v : ι→V) : Matrix ι ι ℝ := fun i j=>inner ℝ (v i) (v j)
  have hg : gram u = gram a + gram b := funext₂ h
  let F (v : ι→V) (z : Noise) := Complex.exp ((t ⬝ᵥ (z ∘ v):ℝ)*Complex.I)
  rw [MarkedPhoton.photonCharacteristic,integral_map m.aemeasurable (by fun_prop)]
  change _=Complex.exp (-((t ⬝ᵥ (gram u *ᵥ t):ℝ):ℂ)/2)
  calc
    _ = ∫ z, F a z.1*F b z.2 ∂noise.prod noise := by
      apply integral_congr_ae
      exact ae_of_all _ fun z=> by simp only [F,dotProduct_add,Complex.ofReal_add,add_mul,Complex.exp_add]
    _ = _ := by
      rw [integral_prod_mul]
      unfold F
      rw [characteristic,characteristic,←Complex.exp_add,hg,add_mulVec,dotProduct_add,Complex.ofReal_add]
      congr 1
      unfold gram
      ring

theorem same_law {D : Type} [TopologicalSpace D] [PolishSpace D]
    [MeasurableSpace D] [BorelSpace D] {ι : Type} [Countable ι]
    (f : D→ι→ℝ) (hf : Continuous f) (inj : Function.Injective f)
    (X : Noise→D) (mX : Measurable X) (Y : Noise × Noise→D) (mY : Measurable Y)
    (u a b : ι→V)
    (hx : ∀ i, ∀ᵐ z ∂noise, f (X z) i=z (u i))
    (hy : ∀ i, ∀ᵐ z ∂noise.prod noise, f (Y z) i=z.1 (a i)+z.2 (b i))
    (h : ∀ i j,inner ℝ (u i) (u j)=inner ℝ (a i) (a j)+inner ℝ (b i) (b j)) :
    noise.map X=(noise.prod noise).map Y := by
  classical
  have emb := hf.measurableEmbedding inj
  let P (I : Finset ι) := noise.map (fun z=>z ∘ (fun i : I=>u i))
  haveI (I : Finset ι) : IsFiniteMeasure (P I) := by unfold P;infer_instance
  have hX : IsProjectiveLimit (α:=fun _=>ℝ) ((noise.map X).map f) P := by
    intro I
    rw [Measure.map_map hf.measurable mX,Measure.map_map (Finset.measurable_restrict I)
      (hf.measurable.comp mX)]
    exact Measure.map_congr ((ae_all_iff.mpr hx).mono fun z hz=>funext fun i=>hz i)
  have hY : IsProjectiveLimit (α:=fun _=>ℝ) (((noise.prod noise).map Y).map f) P := by
    intro I
    rw [Measure.map_map hf.measurable mY,Measure.map_map (Finset.measurable_restrict I)
      (hf.measurable.comp mY)]
    refine Eq.trans ?_ (sum_projection (fun i : I=>u i) (fun i : I=>a i) (fun i : I=>b i)
      (fun i j=>h i j))
    exact Measure.map_congr ((ae_all_iff.mpr hy).mono fun z hz=>funext fun i=>hz i)
  exact (emb.comap_map _).symm.trans ((congrArg (Measure.comap f) (hX.unique hY)).trans (emb.comap_map _))

end CircleClock

end UV.OpticalMoment
