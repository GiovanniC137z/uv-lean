import UV.OpticalEndpointSlab
import UV.OpticalEndpointDefect
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! Take the actual unrestricted product of normalized diagonal entries over the spatial mode lattice. The price is a single exponential of the optical occupation. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Model
variable {cal : Bool} (M : Model cal)

def determinant (N : ℕ) (p : M.Path) (φ : ℝ→ℂ) : ℂ := (∏' k,M.factor p φ k)^N

theorem product_one {ι : Type} {s : Finset ι} {f : ι→ℝ}
    (h : ∀ i∈s,1≤f i) : 1≤∏ i∈s,f i := by
  simpa only [Finset.prod_const_one] using
    (Finset.prod_le_prod (f:=fun _=>(1:ℝ)) (fun _ _=>zero_le_one) h)

theorem uniform_absolute_product :
    ∃ C : ℝ,0≤C ∧ ∀ y : Spatial, ∀ p : M.Path,M.inside p → ∀ φ : ℝ→ℂ,Continuous φ → (∀ t,‖φ t‖=1) →
      Summable (fun k=>‖(M.placed y).factor p φ k-1‖) ∧ Multipliable ((M.placed y).factor p φ) ∧
      ∀ s : Finset Site,1≤‖∏ k ∈ s,(M.placed y).factor p φ k‖ ∧
        ‖∏ k ∈ s,(M.placed y).factor p φ k‖≤exp (C*M.B p) := by
  obtain ⟨C,hC,b⟩:=M.uniform_finite_cost
  refine ⟨C,hC,?_⟩
  intro y p hp φ u v
  let a (k : Site):=Flow.area ((M.placed y).field p φ k) M.T
  have n (k):0≤a k:=Flow.area_nn _ M.ht.le
  have s : Summable a:=summable_of_sum_le n (b y p hp φ u v)
  have h (k) : a k≤C*M.B p :=
    (le_of_eq (Finset.sum_singleton (f:=a) k).symm).trans (b y p hp φ u v {k})
  have d : Summable (fun k=>‖(M.placed y).factor p φ k-1‖) := by
    apply (s.mul_left (exp (C*M.B p))).of_nonneg_of_le fun _=>norm_nonneg _
    intro k
    exact (Flow.defect M.hm (M.drive_c p ((M.placed y).charged k) u) M.ht.le).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (h k)) (n k))
  refine ⟨d,?_,?_⟩
  · have m:=Complex.multipliable_one_add_of_summable (f:=fun k=>(M.placed y).factor p φ k-1) d.of_norm
    simpa only [show ∀ z : ℂ,1+(z-1)=z by intro z; ring] using m
  intro l
  rw [norm_prod]
  refine ⟨product_one (fun k _=>((M.placed y).single_cost p u k).1),?_⟩
  refine (Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun k _=>
    (Flow.vacuum_band M.hm (M.drive_c p ((M.placed y).charged k) u) M.ht.le).2)).trans ?_
  rw [←exp_sum]
  exact exp_le_exp.mpr (b y p hp φ u v l)

theorem absolute_product :
    ∃ C : ℝ,0≤C ∧ ∀ p : M.Path,M.inside p → ∀ φ : ℝ→ℂ,Continuous φ → (∀ t,‖φ t‖=1) →
      Summable (fun k=>‖M.factor p φ k-1‖) ∧ Multipliable (M.factor p φ) ∧
      ∀ s : Finset Site,1≤‖∏ k ∈ s,M.factor p φ k‖ ∧
        ‖∏ k ∈ s,M.factor p φ k‖≤exp (C*M.B p) := by
  obtain ⟨C,h,g⟩:=M.uniform_absolute_product
  exact ⟨C,h,g M.bias⟩

theorem uniform_determinant_band (N : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ y : Spatial, ∀ p : M.Path,M.inside p → ∀ φ : ℝ→ℂ,Continuous φ → (∀ t,‖φ t‖=1) →
      1≤‖(M.placed y).determinant N p φ‖ ∧ ‖(M.placed y).determinant N p φ‖≤exp (C*M.B p) := by
  obtain ⟨C,hC,b⟩:=M.uniform_absolute_product
  refine ⟨(N:ℝ)*C,by positivity,?_⟩
  intro y p hp φ u v
  obtain ⟨_,h,q⟩:=b y p hp φ u v
  have t:= (show Tendsto (fun s : Finset Site=>∏ k ∈ s,(M.placed y).factor p φ k)
    atTop (𝓝 (∏' k,(M.placed y).factor p φ k)) from h.hasProd).norm
  rw [determinant,norm_pow,mul_assoc,exp_nat_mul]
  exact ⟨one_le_pow₀ (ge_of_tendsto t (Eventually.of_forall fun s=>(q s).1)),
    pow_le_pow_left₀ (norm_nonneg _) (le_of_tendsto t (Eventually.of_forall fun s=>(q s).2)) N⟩

theorem determinant_band (N : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ p : M.Path,M.inside p → ∀ φ : ℝ→ℂ,Continuous φ → (∀ t,‖φ t‖=1) →
      1≤‖M.determinant N p φ‖ ∧ ‖M.determinant N p φ‖≤exp (C*M.B p) := by
  obtain ⟨C,h,g⟩:=M.uniform_determinant_band N
  exact ⟨C,h,g M.bias⟩

theorem determinant_real (N : ℕ) (p : M.Path) (hp : M.inside p) :
    (M.determinant N p (fun _=>1)).im=0 ∧ 1≤(M.determinant N p (fun _=>1)).re := by
  let φ : ℝ→ℂ:=fun _=>1
  have u : Continuous φ:=continuous_const
  obtain ⟨_,_,b⟩:=M.absolute_product
  obtain ⟨_,h,_⟩:=b p hp φ u (fun _=>norm_one)
  have q (k : Site) : 1≤(M.factor p φ k).re ∧ ((M.factor p φ k).re:ℂ)=M.factor p φ k :=
    Flow.diagonal_pos M.hm (M.drive_c p (M.charged k) u)
      (fun t=>by simp [field,drive,φ]) M.ht.le
  have t:= (show Tendsto (fun s : Finset Site=>∏ k ∈ s,M.factor p φ k)
    atTop (𝓝 (∏' k,M.factor p φ k)) from h.hasProd).pow N
  have w (s : Finset Site) :
      (∏ k ∈ s,M.factor p φ k)^N=(((∏ k ∈ s,(M.factor p φ k).re)^N:ℝ):ℂ) := by
    rw [Complex.ofReal_pow,Complex.ofReal_prod]
    exact congrArg (·^N) (Finset.prod_congr rfl (fun k _=>(q k).2.symm))
  constructor
  · exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp t)
      (tendsto_const_nhds.congr (fun s=>by simp only [Function.comp_apply,w,Complex.ofReal_im]))
  · apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp t)
    exact Eventually.of_forall fun s=>by
      simp only [Function.comp_apply,w,Complex.ofReal_re]
      exact one_le_pow₀ (product_one fun k _=>(q k).1)

end Model

end UV.OpticalMoment
