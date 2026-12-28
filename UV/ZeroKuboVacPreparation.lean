import UV.ZeroKuboVacUniformForm
import UV.ZeroKuboVacDeterminant
import UV.ZeroKuboVacCharges

/-! Common-sample identification with the actual finite-slab vacuum. For each coupling the same sequence realizes the unexpanded matter weight almost surely for every choice of slot basis. The probes themselves have no harmonic attenuation. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {m σ g R a : ℝ} (hr : 0<R) (ha : 0<a) (hs : 0<σ)
    (hg : 2*|g|<m) (hR : 1≤R) (L q : ℝ)

def vacuumDet {J : Type*} [DecidableEq J] (R L : ℝ) (b : HilbertBasis J ℂ (Lp ℂ 2 (slab L R)))
    (B : Background R) (hm : 0≤m) (q g : ℝ) (hs : 0<σ) (hp : 0<side R) :=
  let U := twoBandSlabOperator true L B.cf B.cs hm q g hs hp hp hp
  let V := twoBandSlabOperator false L B.cf B.cs hm q g hs hp hp hp
  schurNuclearDet (fun i => V.adjoint (b i)) (fun i => U (b i))

include hs hg hR
theorem determinant_limit :
    let hm : 0 ≤ m := (abs_nonneg g).trans (by linarith [abs_nonneg g])
    ∃ u : ℕ → ℕ,Tendsto u atTop atTop ∧
      ∀ᵐ x ∂white Key, ∀ {J : Type} [DecidableEq J] (b : HilbertBasis J ℂ (Lp ℂ 2 (slab L R))),
      Tendsto (fun i => vacuumDet R L b (fields hr a (cut (panels (u i)) x)) hm q g hs
        (side_pos hr)) atTop (𝓝 (matter hr ha m σ g L q x:ℂ)) := by
  intro hm
  obtain ⟨u,hu,he⟩ := weight_limit_ae hr ha hs hg hR L q
  refine ⟨u,hu,he.mono fun x hx => ?_⟩
  intro J _ b
  have hv (i) : vacuumDet R L b (fields hr a (cut (panels (u i)) x)) hm q g hs (side_pos hr) =
      (weightProj hr m σ g a L q (u i) x:ℂ) := determinant hs hg hR L q _ b
  simp_rw [hv]
  exact (Complex.continuous_ofReal.tendsto _).comp hx

theorem panel_covariance {F : FieldTest} (hc : ∀ t,Continuous (F t))
    (hf : Admissible R (spectrum R F)) :
    Tendsto (fun j => variance (white Key) (matter hr ha m σ g L q)
      (fun x => pairingField hr (cut (panels j) x) F)) atTop
        (𝓝 (connected hr ha m σ g L q F)) := by
  have h := variance_cont (μ := white Key) (matter_meas hr ha hs hg hR L q).aestronglyMeasurable
    (ae_of_all _ (dominated hr ha hs hg hR L q))
  exact ((h.tendsto _).comp (tested_limit hr hf)).congr
    (fun j => variance_ae _ (panel_identification hr hc hf j))

end UV.SlabPhoton.Vacuum
