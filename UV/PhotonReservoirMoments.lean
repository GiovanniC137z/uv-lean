import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! The massless atom and the single massive atom matching the first three
moments of the measured pair continuum. -/
noncomputable section
open MeasureTheory Set Filter
namespace UV.PhotonReservoir

def mass (μ : Measure ℝ) := ∫ _ : ℝ, (1:ℝ) ∂μ
def first (μ : Measure ℝ) := ∫ s : ℝ, s ∂μ
def second (μ : Measure ℝ) := ∫ s : ℝ, s^2 ∂μ
def node (μ : Measure ℝ) := second μ / first μ
def heavy (μ : Measure ℝ) := first μ ^ 2 / second μ
def light (μ : Measure ℝ) := mass μ - heavy μ

structure PairData (μ : Measure ℝ) : Prop where
  support_nonneg : ∀ᵐ s ∂μ, 0≤s
  integrable_first : Integrable (fun s : ℝ => s) μ
  integrable_second : Integrable (fun s : ℝ => s^2) μ
  positive_first : 0<first μ

variable {μ : Measure ℝ}

theorem node_pos (D : PairData μ) : 0<node μ := by
  apply div_pos _ D.positive_first
  apply lt_of_le_of_ne (integral_nonneg fun x => sq_nonneg x)
  intro h
  have H := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all μ (fun x => sq_nonneg x)) D.integrable_second).mp h.symm
  have h₁ : first μ=0 := by
    rw [first,←integral_zero (μ:=μ) (G:=ℝ)]
    apply integral_congr_ae
    filter_upwards [H] with x hx
    simpa using hx
  exact D.positive_first.ne' h₁

private theorem centered {ν : Measure ℝ} [IsFiniteMeasure ν] (Dν : PairData ν) (b : ℝ) :
    Integrable (fun s : ℝ => (s-b)^2) ν ∧
    (∫ s,(s-b)^2 ∂ν)=second ν-2*b*first ν+b^2*mass ν := by
  have eq : (fun s : ℝ => (s-b)^2)=fun s => s^2-2*b*s+b^2 := by funext; ring
  have hi : Integrable (fun s : ℝ => s^2-2*b*s) ν := Dν.integrable_second.sub (Dν.integrable_first.const_mul (2*b))
  rw [eq]
  refine ⟨hi.add (integrable_const _),?_⟩
  rw [integral_add hi (integrable_const _),integral_sub Dν.integrable_second (Dν.integrable_first.const_mul _),
    integral_const_mul,integral_const,mass,integral_const]
  simp only [smul_eq_mul,mul_one,first,second]; ring

/-- Minimum massive residue among *all* positive reservoirs matching the
first and second moments. Equality characterizes concentration at the node. -/
theorem minimum_residue (D : PairData μ) {ν : Measure ℝ} [IsFiniteMeasure ν] (Dν : PairData ν)
    (h₁ : first ν=first μ) (h₂ : second ν=second μ) :
    heavy μ≤mass ν ∧ (heavy μ=mass ν ↔ ∀ᵐ s ∂ν,s=node μ) := by
  have bp := node_pos D
  have k₁ := D.positive_first
  have k₂ : 0<second μ := (div_pos_iff_of_pos_right k₁).mp bp
  obtain ⟨hi,form⟩ := centered Dν (node μ)
  rw [h₁,h₂] at form
  have moment : (∫ s,(s-node μ)^2 ∂ν)=(node μ)^2*(mass ν-heavy μ) := by
    rw [form]; unfold node heavy; field_simp; ring
  have pos := integral_nonneg (μ:=ν) fun s => sq_nonneg (s-node μ)
  rw [moment] at pos
  refine ⟨sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (sq_pos_of_pos bp)).mp pos),?_⟩
  have zero := integral_eq_zero_iff_of_nonneg_ae (ae_of_all ν fun s => sq_nonneg (s-node μ)) hi
  rw [moment] at zero
  constructor
  · intro eq
    have H := zero.mp (by rw [eq,sub_self,mul_zero])
    filter_upwards [H] with s hs
    simpa [sub_eq_zero] using hs
  · intro H
    have hs := zero.mpr (H.mono (fun s h => by simp [h]))
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left (sq_pos_of_pos bp).ne')).symm

/-- Unique nonnegative moment match, with a permanent independent unit
massless pole excluded from the three matching equations. -/
theorem unique_reservoir [IsFiniteMeasure μ] (D : PairData μ) :
    0<node μ ∧ 0<heavy μ ∧ 0≤light μ ∧
    ∀ (b c z : ℝ), (z+c=mass μ ∧ c*b=first μ ∧ c*b^2=second μ) ↔
      (b=node μ ∧ c=heavy μ ∧ z=light μ) := by
  have bp := node_pos D
  have k₁ := D.positive_first
  have k₂ := (div_pos_iff_of_pos_right k₁).mp bp
  refine ⟨bp,div_pos (sq_pos_of_pos k₁) k₂,sub_nonneg.mpr (minimum_residue D D rfl rfl).1,?_⟩
  intro b c z
  constructor
  · rintro ⟨hz,hc,hb⟩
    have bn : b=node μ := (eq_div_iff k₁.ne').mpr (by rw [←hc,←hb]; ring)
    have cn : c=heavy μ := (eq_div_iff k₂.ne').mpr (by rw [←hc,←hb]; ring)
    exact ⟨bn,cn,by dsimp [light]; linarith only [hz,cn]⟩
  · rintro ⟨rfl,rfl,rfl⟩
    dsimp [light,heavy,node]; constructor
    · ring
    · constructor <;> field_simp

end UV.PhotonReservoir
