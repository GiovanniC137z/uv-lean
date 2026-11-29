import UV.ChargedRadialLowest
import UV.ChargedBridgeWilson
import Mathlib.Analysis.PSeries

/-! Complete normalized real radial bases for the two signs of every
nonzero angular momentum, with a summable bound on the squared Green
eigenvalues over both the radial and angular indices. -/

noncomputable section
open MeasureTheory Set Real UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped Topology ENNReal
namespace UV.ChargedBridge

abbrev AngularCharge := {j : ℤ // j ≠ 0}

def angularScale (J : AngularCharge) := |((J:ℤ):ℝ)|/3

theorem angularScale_pos (J : AngularCharge) : 0 < angularScale J := by
  have hj : ((J:ℤ):ℝ) ≠ 0 := by exact_mod_cast J.property
  exact div_pos (abs_pos.mpr hj) (by norm_num)

private theorem scale_mode {J : AngularCharge} {E : ℝ} {u g : ℝ → ℝ} :
    NormalizedDirichletMode (3*angularScale J) E u g ↔ NormalizedDirichletMode (J:ℤ) E u g := by
  have hj : 3*angularScale J = |((J:ℤ):ℝ)| := by dsimp [angularScale]; ring
  have he (r : ℝ) : potential (3*angularScale J) r = potential (J:ℤ) r := by rw [hj]; simp [potential]
  constructor <;> intro h <;> refine ⟨h.cont,h.zero,h.one,h.first,?_,h.normalized⟩
  · simpa only [he] using h.second
  · simpa only [he] using h.second

/-- The heat-transition bridge of an actual lowest classical solution
has all inverse moments and supports every finite Wilson visit budget. -/
theorem lowest_charged_return (J : AngularCharge) :
    ∃ E u g, NormalizedDirichletMode (J:ℤ) E u g ∧
      (∀ E' v h, NormalizedDirichletMode (J:ℤ) E' v h → E ≤ E') ∧
      let ρ := normalizedDuration (midpointLaw u)
      IsProbabilityMeasure ρ ∧ ρ {0} = 0 ∧
      (∀ p : ℝ, 0 < p → (∫⁻ L in Ioi (0:ℝ), ENNReal.ofReal (L^(-p)) ∂ρ) < ⊤) ∧
      ∀ n : ℕ, (∫⁻ L in Ici (0:ℝ), (wilsonVisitBudget L)^n ∂ρ) < ⊤ := by
  obtain ⟨⟨u,g,hu⟩,hmin⟩ := lowest_classical_mode (angularScale_pos J)
  have h := scale_mode.mp hu
  refine ⟨_,u,g,h,fun E v h hv => hmin E v h (scale_mode.mpr hv),?_⟩
  exact charged_mode_normalized_wilson (by exact_mod_cast J.property)
    ((by positivity : (0:ℝ) < 2+((J:ℤ):ℝ)^2).trans h.energy_floor).le
    h.cont h.zero h.first h.second h.normalized

structure ChargedBasis (J : AngularCharge) where
  index : Type
  basis : HilbertBasis index ℝ RealRadialL2
  energy : index → ℝ
  u : index → ℝ → ℝ
  g : index → ℝ → ℝ
  classicalMode : ∀ i, NormalizedDirichletMode (J:ℤ) (energy i) (u i) (g i)
  represents : ∀ i, ∀ᵐ r ∂radialMeasure, basis i r = u i r
  eigen : ∀ i, greenOperator (angularScale_pos J) (basis i) = (energy i)⁻¹ • basis i

theorem charged_basis_exists (J : AngularCharge) : Nonempty (ChargedBasis J) := by
  classical
  let hc := angularScale_pos J
  obtain ⟨ι,b,eigVal,heig⟩ := greenOperator_eigenbasis hc
  have hn (i : ι) : eigVal i ≠ 0 := by
    intro hzero
    have he : greenOperator hc (b i) = greenOperator hc 0 := by simp [heig i,hzero]
    exact (b.orthonormal.ne_zero i) (greenOperator_injective hc he)
  choose u g hC hz h1 hfu hdu hdg using fun i => greenOperator_classical_mode hc (hn i) (b i) (heig i)
  refine ⟨⟨ι,b,fun i => (eigVal i)⁻¹,u,g,fun i => scale_mode.mp ?_,hfu,fun i => by simpa using heig i⟩⟩
  exact ⟨(hC i).continuousOn,hz i,h1 i,hdu i,hdg i,by rw [radial_norm (b i) (u i) (hfu i),b.orthonormal.norm_eq_one i,one_pow]⟩

def chargedBasis (J : AngularCharge) := Classical.choice (charged_basis_exists J)

theorem basis_square_trace (J : AngularCharge) (b : ChargedBasis J) :
    Summable (fun i => (b.energy i)⁻¹^2) ∧
    (∑' i, (b.energy i)⁻¹^2) ≤ (1 / ((J:ℤ):ℝ)^2) / 4 := by
  have he (i : b.index) : ‖greenOperator (angularScale_pos J) (b.basis i)‖^2 = (b.energy i)⁻¹^2 := by
    rw [b.eigen,norm_smul,b.basis.orthonormal.norm_eq_one,mul_one,Real.norm_eq_abs,sq_abs]
  have hs := greenOperator_square_columns b.basis (angularScale_pos J)
  simp_rw [he] at hs
  refine ⟨hs,hs.tsum_le_of_sum_le (fun s => ?_)⟩
  have h := greenOperator_square_partial b.basis (angularScale_pos J) s
  simp_rw [he] at h
  calc
    _ ≤ _ := h
    _ = _ := by unfold angularScale; rw [inv_pow,←one_div,(show 6*(|((J:ℤ):ℝ)|/3)=2*|((J:ℤ):ℝ)| by ring),mul_pow,sq_abs]; ring

theorem all_charges_square_trace (b : (J : AngularCharge) → ChargedBasis J) :
    Summable (fun i : (Σ J : AngularCharge, (b J).index) => ((b i.1).energy i.2)⁻¹^2) := by
  apply (summable_sigma_of_nonneg (fun _ => sq_nonneg _)).mpr
  refine ⟨fun J => (basis_square_trace J _).1,?_⟩
  apply Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => sq_nonneg _) (fun J => (basis_square_trace J _).2)
  exact (((Real.summable_one_div_int_pow (p := 2)).mpr (by decide)).comp_injective
    (Subtype.val_injective (p := fun j : ℤ => j ≠ 0))).div_const 4

end UV.ChargedBridge
