import UV.SoftMassResponseDepth
import UV.SoftMassResponseRatio
import UV.EuclideanLatticeGaussianLimit

/-! One bubble per unit four-volume. We keep the fixed external
momentum in the second Dirac factor while rescaling the mesh. -/
noncomputable section
open Filter Real MeasureTheory Set
open scoped Topology RealInnerProductSpace
namespace UV.SoftMass.Torus
open EuclideanLattice

def pair (m : ℝ) (i : Fin 4) (k l : DiracMomentum) : ℝ :=
  4*(⟪k,l⟫+m^2-2*k i*l i)/((‖k‖^2+m^2)*(‖l‖^2+m^2))

theorem pair_eq (m : ℝ) (i : Fin 4) (k l : DiracMomentum) :
    (pair m i k l:ℂ) = vertexTrace m i k l := by
  rw [←neg_inj,←trace_sign,bareWardLine_diagonal_mixed_trace,←Complex.ofReal_neg,
    Complex.ofReal_inj,pair]
  ring

def term (L m e : ℝ) (i : Fin 4) (Q k : DiracMomentum) :=
  -e^2 / (2*π)^4 * exp (-2*L*(‖k‖+‖k+Q‖))*pair m i k (k+Q)

theorem term_eq (L m e : ℝ) (i : Fin 4) (Q k : DiracMomentum) :
    (term L m e i Q k : ℂ) = density L m e i Q k := by
  rw [term,Complex.ofReal_mul,pair_eq,density]

theorem term_measurable (L m e : ℝ) (i : Fin 4) (Q : DiracMomentum) :
    Measurable (term L m e i Q) := by
  unfold term pair
  fun_prop

theorem term_integrable {L : ℝ} (hL : 0 < L) (m e : ℝ) (i : Fin 4) (Q : DiracMomentum) :
    Integrable (term L m e i Q) := by
  have h := (density_integrable hL m e i Q).re
  simpa only [←term_eq,Complex.ofReal_re] using h

theorem term_zero (e : ℝ) (i : Fin 4) :
    (∫ k,term 1 0 e i 0 k) = -e^2/(64*π^2) := by
  have h := (soft_limit (L:=1) zero_lt_one 0 e i)
  have z : (transverse 1 0 e i 0) = (coefficient 1 0 e : ℂ) :=
    tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds (x:=transverse 1 0 e i 0))
      (h.mono_left (pure_le_nhds (0:DiracMomentum))) (show _ from rfl)
  rw [transverse,coefficient_ward,oqed_qedKappa_massless (by norm_num) le_rfl] at z
  simp_rw [←term_eq] at z
  rw [integral_complex_ofReal,Complex.ofReal_inj] at z
  rw [z]
  ring

theorem pair_scale {L : ℝ} (hL : 0 < L) (m : ℝ) (i : Fin 4) (k l : DiracMomentum) :
    pair (L*m) i (L • k) (L • l) = L⁻¹^2*pair m i k l := by
  simp only [pair,real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_of_nonneg hL.le,
    PiLp.smul_apply,smul_eq_mul]
  rw [show L*(L*⟪k,l⟫)+(L*m)^2-2*(L*k i)*(L*l i) =
    L^2*(⟪k,l⟫+m^2-2*k i*l i) by ring,
    show (L*‖k‖)^2+(L*m)^2=L^2*(‖k‖^2+m^2) by ring,
    show (L*‖l‖)^2+(L*m)^2=L^2*(‖l‖^2+m^2) by ring]
  field_simp

theorem term_scale {L : ℝ} (hL : 0 < L) (m e : ℝ) (i : Fin 4) (Q k : DiracMomentum) :
    L^4 * term 1 (L*m) e i (L • Q) (L • k) = L^2 * term L m e i Q k := by
  rw [term,←smul_add,pair_scale hL,norm_smul,norm_smul,Real.norm_of_nonneg hL.le,
    ←mul_add,←mul_assoc,mul_one,term]
  field_simp

def bubble (L m e : ℝ) (i : Fin 4) (Q : DiracMomentum) :=
  ∑' k : Index 4, term L m e i Q (gridPoint 1 k)

def sample (L m e : ℝ) (i : Fin 4) (Q x : DiracMomentum) :=
  term 1 (L*m) e i (L • Q) (cellPoint L x)

theorem sample_measurable (L m e : ℝ) (i : Fin 4) (Q : DiracMomentum) :
    Measurable (sample L m e i Q) :=
  (term_measurable _ _ _ _ _).comp (cell_point_measurable L)

theorem sample_sum {L m e : ℝ} (hL : 0 < L) (i : Fin 4) (Q : DiracMomentum)
    (hi : Integrable (sample L m e i Q)) :
    HasSum (fun k : Index 4 => L^2 * term L m e i Q (gridPoint 1 k)) (∫ x,sample L m e i Q x) := by
  have h := grid_integral hL (term 1 (L*m) e i (L • Q)) hi
  have eq (j : Index 4) : gridPoint L j = L • gridPoint 1 j := by
    ext a
    simp [gridPoint]
  simpa only [eq,term_scale hL] using h

end UV.SoftMass.Torus
