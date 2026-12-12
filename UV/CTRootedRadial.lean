import UV.CTRootedGraph

/-! Select the radial representative at low momentum and the original
connection elsewhere. The normalized field has a bound independent of
the momentum, including at zero. Every readout is a real-linear
functional of the actual components of this field. -/

noncomputable section
open Matrix MeasureTheory Finset
open scoped Matrix.Norms.L2Operator ContDiff

namespace UV.SectorPlane

variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

open scoped RealInnerProductSpace

abbrev CTFieldMode := ThinCurrentPlane → ThinCurrentPlane → ℂ

def ctRawMode (z : ℂ) (k : ThinCurrentPlane) (e : UnitVector ThinCurrentPlane) : CTFieldMode :=
  fun Y v => z*(⟪e.val,v⟫:ℂ)*thinPlaneWave k Y

def ctSelectedMode (z : ℂ) (k p X : ThinCurrentPlane) (e : UnitVector ThinCurrentPlane) : CTFieldMode :=
  if ‖p‖ ≤ 1 then rootedMode z k X e else ctRawMode z k e

def ctNormalizedMode (z : ℂ) (k p X : ThinCurrentPlane) (e : UnitVector ThinCurrentPlane) : CTFieldMode :=
  if ‖p‖ ≤ 1 then ctRadialUnit z k X e (ctAxis p) else ctRawMode z k e

theorem ct_selected_mode_factor (z : ℂ) (k p X : ThinCurrentPlane) (e : UnitVector ThinCurrentPlane)
    (h : ∀ d v, radialWedge k e.val d v = radialWedge p e.val d v) :
    ctSelectedMode z k p X e = (min 1 ‖p‖) • ctNormalizedMode z k p X e := by
  by_cases hp : ‖p‖ ≤ 1
  · funext Y v
    simp only [ctSelectedMode,ctNormalizedMode,if_pos hp,Pi.smul_apply,Complex.real_smul,min_eq_right hp]
    exact ct_radial_axis _ _ _ _ _ _ _ (h _ _)
  · simp only [ctSelectedMode,ctNormalizedMode,if_neg hp,min_eq_left (le_of_not_ge hp),one_smul]

theorem ct_normalized_bound (z : ℂ) (k p X : ThinCurrentPlane) (e : UnitVector ThinCurrentPlane)
    (Y v : ThinCurrentPlane) :
    ‖ctNormalizedMode z k p X e Y v‖ ≤ ‖z‖*((1+2*‖Y-X‖)*‖v‖) := by
  have hw (x) : ‖thinPlaneWave k x‖ = 1 := by simp [thinPlaneWave,Complex.norm_exp,Complex.mul_re]
  unfold ctNormalizedMode
  split
  · rw [ct_radial_unit_identity]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ‖z‖*((1+2*‖Y-X‖)*‖v‖)) (fun t ht => ?_)).trans_eq (by simp)
    rw [Set.uIoc_of_le zero_le_one] at ht
    simp only [norm_mul,Complex.norm_I,hw,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ht.1.le]
    apply (mul_le_of_le_one_left (by positivity) ht.2).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (radial_wedge_bound (ctAxis p).val (Y-X) v e).trans
    rw [(ctAxis p).property,mul_one]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
  · simp only [ctRawMode,norm_mul,hw,mul_one,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (abs_real_inner_le_norm e.val v).trans
    rw [e.property,one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (by positivity))

theorem ct_selected_connection (z : ℂ) (k p X : ThinCurrentPlane) (e : UnitVector ThinCurrentPlane)
    (Y v : ThinCurrentPlane) :
    (ctSelectedMode z k p X e Y v).re =
      (if ‖p‖ ≤ 1 then rootedConnection z k X e else rootedOriginalConnection z k e) Y v := by
  by_cases hp : ‖p‖ ≤ 1
  · simp only [ctSelectedMode,if_pos hp,rooted_connection_apply]
  · simp only [ctSelectedMode,if_neg hp,ctRawMode,rootedOriginalConnection]
    change (z*(_ : ℂ)*_).re = (z*thinPlaneWave k Y).re*⟪e.val,v⟫
    rw [mul_right_comm,Complex.mul_re]
    simp

theorem ct_selected_closed_loop (z : ℂ) (k p X : ThinCurrentPlane) (e : UnitVector ThinCurrentPlane)
    (Y : ℕ → ThinCurrentPlane) (n : ℕ) (h : Y n = Y 0) :
    (∑ j ∈ Finset.range n, wilsonLineIntegral
      (if ‖p‖ ≤ 1 then rootedConnection z k X e else rootedOriginalConnection z k e)
        (Y j) (Y (j+1)-Y j)) =
    ∑ j ∈ Finset.range n, wilsonLineIntegral (rootedOriginalConnection z k e) (Y j) (Y (j+1)-Y j) := by
  split
  · exact rooted_loop_gauge _ _ _ _ _ _ h
  · rfl

/-- Finite real-linear observations of a plane mode. -/
structure CTReadout (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  count : ℕ
  point : Fin count → ThinCurrentPlane
  velocity : Fin count → ThinCurrentPlane
  coordinate : Fin count → ℂ →L[ℝ] P

namespace CTReadout

variable (L : CTReadout P)

def value (f : CTFieldMode) := ∑ i, L.coordinate i (f (L.point i) (L.velocity i))

theorem scale (f : CTFieldMode) (t : ℝ) : L.value (t • f) = t • L.value f := by
  simp only [value,Pi.smul_apply,map_smul,Finset.smul_sum]

theorem bounded (z : ℂ) (X : ThinCurrentPlane) :
    ∃ B : ℝ, ∀ k p e, ‖L.value (ctNormalizedMode z k p X e)‖ ≤ B := by
  refine ⟨∑ i, ‖L.coordinate i‖*(‖z‖*((1+2*‖L.point i-X‖)*‖L.velocity i‖)),fun k p e => ?_⟩
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun i _ => ((L.coordinate i).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (ct_normalized_bound _ _ _ _ _ _ _) (norm_nonneg _))

end CTReadout
end UV.SectorPlane
