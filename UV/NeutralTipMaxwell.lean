import UV.ContinueOrderedTorusPhoton
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Equal-time one-hop Maxwell variance on the reciprocal spatial torus.
Each nonzero mode contributes the orthogonal projection of the actual
lifted displacement and the Fourier integral along that straight chord. -/
noncomputable section
open Real MeasureTheory Set
open scoped RealInnerProductSpace ENNReal
open UV.SectorPlane
namespace UV.NeutralTipMaxwell

def segment (v : ℝ) : ℂ := ∫ t in (0:ℝ)..1, Complex.exp (Complex.I*(v:ℂ)*(t:ℂ))

theorem segment_norm_le (v : ℝ) : ‖segment v‖≤1 := by
  have h (t : ℝ) : ‖Complex.exp (Complex.I*(v:ℂ)*(t:ℂ))‖ = 1 := by
    simp [Complex.norm_exp,Complex.mul_re]
  simpa [segment] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 1) (fun t _ => (h t).le)

/-- This identity also treats modes perpendicular to the lifted chord, for
which the segment integral is one and its longitudinal variance is zero. -/
theorem segment_endpoint_identity (v : ℝ) :
    v^2*‖segment v‖^2=2*(1-cos v) := by
  by_cases h : v=0
  · simp [h]
  have hc : Complex.I*(v:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr h)
  have he : segment v=(Complex.exp ((v:ℂ)*Complex.I)-1)/(Complex.I*(v:ℂ)) := by
    rw [segment,integral_exp_mul_complex hc]
    simp [mul_comm Complex.I (v:ℂ)]
  have num : ‖Complex.exp ((v:ℂ)*Complex.I)-1‖^2=2*(1-cos v) := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I]
    simp
    ring
  rw [he,norm_div,div_pow,num,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  field_simp

/-- The longitudinal unit vector is retained for every nonzero spatial
momentum. The lift itself is a displacement and has its physical length. -/
def direction (p : Spatial) (hp : p≠0) : UnitVector Spatial :=
  ⟨‖p‖⁻¹ • p,by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]⟩

def transverse (p z : Spatial) : Spatial := (ℝ ∙ p)ᗮ.starProjection z

theorem transverse_orthogonal (p z : Spatial) : ⟪p,transverse p z⟫=0 :=
  ((ℝ ∙ p)ᗮ.starProjection_apply_mem z) _ (Submodule.mem_span_singleton_self _)

theorem transverse_norm_le (p z : Spatial) : ‖transverse p z‖≤‖z‖ :=
  ((ℝ ∙ p)ᗮ.starProjection.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _)
    (ℝ ∙ p)ᗮ.starProjection_norm_le)

theorem transverse_sq (p z : Spatial) (hp : p≠0) :
    ‖transverse p z‖^2=‖z‖^2-⟪(direction p hp).val,z⟫^2 := by
  have hn := norm_ne_zero_iff.mpr hp
  rw [transverse,Submodule.starProjection_orthogonal_val,Submodule.starProjection_singleton,
    norm_sub_sq_real,inner_smul_right,real_inner_comm z p,norm_smul,Real.norm_eq_abs,mul_pow,
    sq_abs,direction,real_inner_smul_left]
  simp only [RCLike.ofReal_real_eq_id,id_eq,real_inner_comm z p]
  field_simp
  ring

def weight (δ : Fin 3 → ℝ) (r : ℝ) (k : OrderedHopWinding) :=
  if k=0 then 0 else exp (-(2*r*‖orderedTorusMomentum δ k‖))/‖orderedTorusMomentum δ k‖

def transverseTerm (δ : Fin 3 → ℝ) (r : ℝ) (z : Spatial) (k : OrderedHopWinding) : ℝ :=
  let p := orderedTorusMomentum δ k
  weight δ r k * ‖transverse p z‖^2 * ‖segment ⟪p,z⟫‖^2

def scalarTerm (δ : Fin 3 → ℝ) (r : ℝ) (z : Spatial) (k : OrderedHopWinding) : ℝ :=
  let p := orderedTorusMomentum δ k
  weight δ r k * ‖z‖^2 * ‖segment ⟪p,z⟫‖^2

def endpointTerm (δ : Fin 3 → ℝ) (r : ℝ) (z : Spatial) (k : OrderedHopWinding) : ℝ :=
  let p := orderedTorusMomentum δ k
  if k=0 then 0 else exp (-(2*r*‖p‖)) * (1-cos ⟪p,z⟫)/‖p‖^3

def variance (δ : Fin 3 → ℝ) (V r : ℝ) (z : Spatial) : ℝ :=
  (∑' k, transverseTerm δ r z k)/(2*V)

def scalarVariance (δ : Fin 3 → ℝ) (V r : ℝ) (z : Spatial) : ℝ :=
  (∑' k, scalarTerm δ r z k)/(2*V)

theorem weight_nonneg (δ : Fin 3 → ℝ) (r : ℝ) (k : OrderedHopWinding) : 0≤weight δ r k := by
  unfold weight; split <;> positivity

theorem transverse_le_scalar (δ : Fin 3 → ℝ) (r : ℝ) (z : Spatial) (k : OrderedHopWinding) :
    0 ≤ transverseTerm δ r z k ∧ transverseTerm δ r z k ≤ scalarTerm δ r z k ∧
      scalarTerm δ r z k ≤ ‖z‖^2*weight δ r k := by
  have w := weight_nonneg δ r k
  have seg := segment_norm_le ⟪orderedTorusMomentum δ k,z⟫
  refine ⟨mul_nonneg (mul_nonneg w (sq_nonneg _)) (sq_nonneg _),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (transverse_norm_le _ _) 2) w) (sq_nonneg _),?_⟩
  apply (mul_le_of_le_one_right (mul_nonneg w (sq_nonneg _))
    ((pow_le_pow_left₀ (norm_nonneg _) seg 2).trans_eq (one_pow 2))).trans_eq
  ring

theorem mode_decomposition {δ : Fin 3 → ℝ} {d : ℝ} (hd : 0<d) (hδ : ∀ i,d≤δ i)
    (r : ℝ) (z : Spatial) (k : OrderedHopWinding) :
    scalarTerm δ r z k = transverseTerm δ r z k + 2*endpointTerm δ r z k := by
  by_cases h : k=0
  · simp [h,scalarTerm,transverseTerm,endpointTerm,weight]
  let p := orderedTorusMomentum δ k
  have n : 0<‖p‖ := hd.trans_le (ordered_torus_gap hd hδ h)
  have hp := norm_pos_iff.mp n
  have seg := segment_endpoint_identity ⟪p,z⟫
  change weight δ r k * ‖z‖^2 * ‖segment ⟪p,z⟫‖^2 =
    weight δ r k * ‖transverse p z‖^2 * ‖segment ⟪p,z⟫‖^2 + 2*_
  rw [transverse_sq p z hp]
  simp only [endpointTerm,weight,if_neg h,direction,real_inner_smul_left]
  change exp (-(2*r*‖p‖))/‖p‖*‖z‖^2*‖segment ⟪p,z⟫‖^2 =
    exp (-(2*r*‖p‖))/‖p‖*(‖z‖^2-(‖p‖⁻¹*⟪p,z⟫)^2)*‖segment ⟪p,z⟫‖^2+
    2*(exp (-(2*r*‖p‖))*(1-cos ⟪p,z⟫)/‖p‖^3)
  field_simp [n.ne']
  linear_combination seg

theorem real_summable_of_envelope {ι : Type*} {f : ι → ℝ} (hf : ∀ i,0≤f i)
    {B : ℝ} (hB : 0≤B) (h : (∑' i, ENNReal.ofReal (f i)) ≤ ENNReal.ofReal B) :
    Summable f ∧ (∑' i, f i) ≤ B := by
  have top := (lt_of_le_of_lt h ENNReal.ofReal_lt_top).ne
  have s : Summable f := by
    simpa only [ENNReal.toReal_ofReal (hf _)] using ENNReal.summable_toReal top
  exact ⟨s,(ENNReal.ofReal_le_ofReal_iff hB).mp ((ENNReal.ofReal_tsum_of_nonneg hf s).trans_le h)⟩

theorem weight_sum {δ : Fin 3 → ℝ} {d r : ℝ} (hd : 0<d) (hδ : ∀ i,d≤δ i) (hr : 0<r) :
    Summable (weight δ r) ∧ (∑' k, weight δ r k) ≤ (26/d)*(exp (2*r*d)/(2*r*d)^2) := by
  apply real_summable_of_envelope (weight_nonneg δ r) (by positivity)
  have source := (ordered_torus_spatial_chord_budgets hd hδ hr).1
  rw [ENNReal.ofReal_mul (by positivity : (0:ℝ)≤26/d)]
  convert source using 2
  funext k
  by_cases h : k=0 <;> simp [weight,h]

/-- The longitudinal subtraction is the exact torus endpoint energy, with
both ends of each displacement and every nonzero spatial mode included. -/
theorem torus_projection_identity {δ : Fin 3 → ℝ} {d V r : ℝ} (hd : 0<d) (hδ : ∀ i,d≤δ i)
    (hr : 0<r) (hV : 0<V) (z : Spatial) :
    Summable (scalarTerm δ r z) ∧ Summable (transverseTerm δ r z) ∧
    Summable (endpointTerm δ r z) ∧
    scalarVariance δ V r z = variance δ V r z + (∑' k, endpointTerm δ r z k)/V := by
  have maj := (weight_sum hd hδ hr).1.mul_left (‖z‖^2)
  have bounds := transverse_le_scalar δ r z
  have ss : Summable (scalarTerm δ r z) := maj.of_nonneg_of_le
    (fun k => (bounds k).1.trans (bounds k).2.1) (fun k => (bounds k).2.2)
  have st := ss.of_nonneg_of_le (fun k => (bounds k).1) (fun k => (bounds k).2.1)
  have dcmp := mode_decomposition hd hδ r z
  have se : Summable (endpointTerm δ r z) := by
    apply ((ss.sub st).div_const 2).congr
    intro k; change (scalarTerm δ r z k-transverseTerm δ r z k)/2=_
    rw [dcmp]; ring
  refine ⟨ss,st,se,?_⟩
  rw [scalarVariance,variance,show scalarTerm δ r z = (fun k => transverseTerm δ r z k + 2*endpointTerm δ r z k)
    from funext dcmp,st.tsum_add (se.mul_left 2),tsum_mul_left]
  field_simp

/-- The global quadratic chord bound comes directly from the full torus
Maxwell series and holds for arbitrarily long windings. -/
theorem long_chord_bound {δ : Fin 3 → ℝ} {d V r : ℝ} (hd : 0<d) (hδ : ∀ i,d≤δ i)
    (hV : 0<V) (hr : 0<r) (hr' : r≤1) (z : Spatial) :
    0≤variance δ V r z ∧ variance δ V r z ≤
      ((26/d)*(exp (2*d)/(2*d)^2)/(2*V))*r⁻¹^2*‖z‖^2 := by
  have w := weight_sum hd hδ hr
  have s := (torus_projection_identity hd hδ hr hV z).2.1
  have bound (k) := transverse_le_scalar δ r z k
  constructor
  · exact div_nonneg (tsum_nonneg fun k => (bound k).1) (by positivity)
  unfold variance
  apply (div_le_div_of_nonneg_right
    (s.tsum_le_tsum (fun k => (bound k).2.1.trans (bound k).2.2) (w.1.mul_left (‖z‖^2)))
    (by positivity : (0:ℝ)≤2*V)).trans
  rw [tsum_mul_left]
  have hExp := exp_le_exp.mpr (show 2*r*d ≤ 2*d by nlinarith [mul_le_mul_of_nonneg_right hr' hd.le])
  calc
    _ ≤ (‖z‖^2*((26/d)*(exp (2*d)/(2*r*d)^2)))/(2*V) := by
      gcongr
      exact w.2.trans (by gcongr)
    _ = _ := by field_simp

end UV.NeutralTipMaxwell
