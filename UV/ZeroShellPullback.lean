import UV.ZeroShellChannels
import UV.ZeroMassFree

/-! The rotation representation on all rest channels at once, with the exact direct sum of Lebesgue measures. Functions are pulled back, so their transformations compose in reverse order. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology ComplexConjugate RealInnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

open UV.InvariantMass
abbrev Rot := Spatial ≃ₗᵢ[ℝ] Spatial
abbrev Internal := State total

def inside (R : Rot) (x : Channels) : Channels := ⟨x.1,R ∘ x.2⟩

theorem inside_cont (R : Rot) : Continuous (inside R) := by
  apply continuous_sigma
  intro n
  exact continuous_sigmaMk.comp (continuous_pi fun i => R.continuous.comp (continuous_apply i))

theorem inside_law (R : Rot) : MeasurePreserving (inside R) total total := by
  have hm := (inside_cont R).measurable
  refine ⟨hm,?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hm hs,total,Measure.sum_apply _ (hm hs),Measure.sum_apply _ hs]
  apply tsum_congr
  intro n
  have hn : Measurable (Sigma.mk n : Relative n → Channels) := continuous_sigmaMk.measurable
  rw [Measure.map_apply hn (hm hs),Measure.map_apply hn hs]
  have h : MeasurePreserving (fun k : Relative n => R ∘ k) :=
    volume_preserving_pi (f:=fun _ : Fin (n+1) => (R : Spatial → Spatial))
      (fun _ => R.measurePreserving)
  exact h.measure_preimage (hn hs).nullMeasurableSet

def internal (R : Rot) : Internal →ₗᵢ[ℂ] Internal :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (inside_law R)

theorem internal_eval (R : Rot) (x : Internal) :
    internal R x =ᵐ[total] x ∘ inside R :=
  Lp.coeFn_compMeasurePreserving _ _

theorem pull_id (R : Rot) (h : ∀ k,R k = k) (x : Internal) :
    internal R x=x := by
  apply Lp.ext
  filter_upwards [internal_eval R x] with k hk
  rw [hk,Function.comp_apply,show inside R k=k by
    obtain ⟨n,u⟩ := k; exact congrArg (Sigma.mk n) (funext fun i => h (u i))]

theorem pull_product (R S T : Rot) (h : ∀ k,T k=S (R k)) (x : Internal) :
    internal R (internal S x) = internal T x := by
  apply Lp.ext
  have h' := (inside_law R).quasiMeasurePreserving.ae (internal_eval S x)
  filter_upwards [internal_eval R (internal S x),internal_eval T x,h'] with k h₁ h₂ h₃
  rw [h₁,h₂,Function.comp_apply,Function.comp_apply,h₃,Function.comp_apply]
  exact congrArg (fun j => x j) (congrArg (Sigma.mk k.1) (funext fun i => (h (k.2 i)).symm))

theorem inside_family {X : Type*} [TopologicalSpace X] (R : X → Rot)
    (h : Continuous (fun p : X × Spatial => R p.1 p.2)) :
    Continuous (fun x => (⟨inside (R x),inside_cont _⟩ : C(Channels,Channels))) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  rw [←continuous_swap_iff]
  apply continuous_iff_continuousAt.mpr
  rintro ⟨⟨n,k⟩,x⟩
  have hc : Continuous (fun p : Relative n × X => (⟨n,fun i => R p.2 (p.1 i)⟩ : Channels)) :=
    continuous_sigmaMk.comp (continuous_pi fun i =>
      h.comp (continuous_snd.prodMk ((continuous_apply i).comp continuous_fst)))
  rw [ContinuousAt,nhds_prod_eq,Sigma.nhds_mk,Filter.map_prod_eq,Filter.tendsto_map'_iff]
  exact hc.tendsto (k,x)

theorem internal_cont {X : Type*} [TopologicalSpace X] (R : X → Rot)
    (h : Continuous (fun p : X × Spatial => R p.1 p.2))
    {f : X → Internal} (hf : Continuous f) :
    Continuous (fun x => internal (R x) (f x)) :=
  hf.compMeasurePreservingLp (inside_family R h) (fun x => inside_law _) (by norm_num)

end UV.MassShell