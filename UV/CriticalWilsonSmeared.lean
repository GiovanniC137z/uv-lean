import UV.CriticalWilsonExternalLimit
import UV.CriticalWilsonGraphSeries

/-! The charge coefficients for smooth external data are the limits of the finite Fourier Wick contractions of the same action. Any approximating family satisfying these bounds gives the same coefficients. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
local notation "μ" => commonGaussian 4
variable {I:Type} [Fintype I]
local notation "E" => (I→ℝ)
namespace Chords
variable (B:Chords) {l:ℕ} (v w:Fin l→SpinSpace B.D.basis)
variable (G:Ground) (F:Family I)
local notation "Z" => (DepthPoint × Sample)
variable (a:B.Admitted G)

variable {J:Sample→ℂ}
include a

theorem approximate {ι:Type} [Preorder ι] [(atTop:Filter ι).IsCountablyGenerated]
    (P:ι→Sample→ℂ) (U:Sample→ℝ)
    (f:∀ S,Insert (P S)) (u:Moment U) (p:∀ S X,‖P S X‖≤U X)
    (k:∀ X,Tendsto (fun S=>P S X) atTop (𝓝 (J X))) (n:ℕ):
    Tendsto (fun S=>B.jet v w G (P S) n) atTop (𝓝 (B.jet v w G J n)):=by
  unfold jet native
  apply tendsto_const_nhds.smul
  let T:=B.actualKernel v w G n 0
  let W:=fun X=>(U X:ℂ)
  have t:=B.tested v w G (e:=0) (n:=n) (Or.inr ⟨rfl,a⟩)
  apply tendsto_integral_filter_of_dominated_convergence (fun z:Z=>‖T z*W z.2‖)
    (.of_forall (fun S=>(B.integrand_meas v w G (f S) n 0).aestronglyMeasurable)) _
    (t.test u.insert).norm
  · exact ae_of_all _ fun z=>by
      simp only [actual_times]
      exact (k z.2).const_mul _
  exact .of_forall fun S=>ae_of_all _ fun z=>by
    simp only [actual_times,T,W,norm_mul,Complex.norm_real,Real.norm_of_nonneg (u.nn _)]
    exact mul_le_mul_of_nonneg_left (p S z.2) (norm_nonneg _)

theorem smear_limit (P:Finset MeanZeroMode→Sample→ℂ) (U:Sample→ℝ)
    (f:∀ S,Fourier B.D (P S)) (u:Moment U) (p:∀ S X,‖P S X‖≤U X)
    (k:∀ X,Tendsto (fun S=>P S X) atTop (𝓝 (J X))) (n:ℕ):
    Tendsto (fun S=>B.bare v w (f S) G n) atTop (𝓝 (B.jet v w G J n)):=by
  simp_rw [fun S=>(B.bare_series v w (f S) G a).symm]
  exact B.approximate v w G a P U (fun S=>(f S).insert) u p k n

theorem smear_series (h:Lifted B.D J):
    ∃ (P:Finset MeanZeroMode→Sample→ℂ) (f:∀ S,Fourier B.D (P S)),
      (∀ X,Tendsto (fun S=>P S X) atTop (𝓝 (J X))) ∧
      ∀ n,Tendsto (fun S=>B.bare v w (f S) G n) atTop (𝓝 (B.jet v w G J n)):=by
  obtain ⟨_,P,U,f,u,p,k⟩:=h
  exact ⟨P,f,k,B.smear_limit v w G a P U f u p k⟩

end Chords
end UV.CriticalWilson
