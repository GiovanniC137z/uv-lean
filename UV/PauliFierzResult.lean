import UV.PauliFierzIntersection
import UV.PauliFierzVariance
import UV.PauliFierzTail
import UV.PauliFierzCharacter

/-! Interacting energy measure of the mobile charge, for every total spatial momentum and real charge. The polynomial expansion refers to electric charge zero at fixed transfer time. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

theorem complex_laplace {t:ℝ} (h:0≤t):
    (↑(∫ q,exp (-t*q) ∂B.ρ x e):ℂ)=⟪embed v,B.T x e t (embed v)⟫:=by
  rw [(B.rho_heat x e h).2,transfer]
  apply Complex.conj_eq_iff_re.mp
  rw [inner_conj_symm]
  exact (Spectral.heat_sa (B.R x e) t).isSymmetric _ _

def positiveLaw (μ:Measure ℝ) (f:ℝ→ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ.support ⊆ Ici B.M ∧
  (∀ t,0≤t→Integrable (fun q=>exp (-t*q)) μ ∧ (∫ q,exp (-t*q) ∂μ)=f t) ∧
  (e≠0→∃ q∈μ.support,∃ r∈μ.support,q≠r)

theorem fixed_law :B.positiveLaw e (B.ρ x e) (B.transfer x e):=
  ⟨inferInstance,Measure.support_subset_of_isClosed isClosed_Ici (B.rho_above x e),
    fun _ h=>B.rho_heat x e h,fun p=>(B.rho_spread x p).two⟩

theorem mixed_law (L:Law):B.positiveLaw e (B.mixed e L) (B.average e L):=by
  refine ⟨inferInstance,Measure.support_subset_of_isClosed isClosed_Ici (B.mixed_above e L),
    fun t h=>⟨?_,B.mixed_laplace e L h⟩,fun p=>(B.mixed_spread e L p).two⟩
  refine (integrable_const (μ:=B.mixed e L) (1:ℝ)).mono'
    (by apply Measurable.aestronglyMeasurable;fun_prop) ?_
  filter_upwards [B.mixed_above e L] with q hq
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (B.rest.le.trans hq))

theorem mobile_transfer (L:Law):
    B.positiveLaw e (B.ρ x e) (B.transfer x e) ∧
    (∫ q,q ∂B.ρ x e)=B.mean x e ∧
    (∫ q,(q-B.mean x e)^2 ∂B.ρ x e)=B.variance x e ∧
    B.positiveLaw e (B.mixed e L) (B.average e L) ∧
    ∀ j:ℕ,∀ t:ℝ,0≤t→
      Integrable (fun r=>B.coeff (L.slot r) j t vac) L.ν ∧
      ∃ c:ℝ,0≤c ∧ ∀ g:ℝ,|g|≤1→
        |B.average g L t - ∑ k∈Finset.range (j+1),g^k*B.coefficient L k t| ≤ c*|g|^(j+1):=
  ⟨B.fixed_law x e,(B.rho_first x e).2,(B.rho_center x e).2,B.mixed_law e L,
    fun j _ h=>⟨B.coefficient_int L j h,B.expansion L j h⟩⟩

end Charge

end UV.PauliFierz
