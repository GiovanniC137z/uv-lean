import UV.SquareMoments
import UV.ContinueHeatMaxwellNativeTrace

/-! The four ordered gamma matrices are the same physical slash matrices used in the native determinant response. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.ClosedSquare
open UV.MarkedPhoton MvPolynomial



open UV.SectorPlane UV.RelativeSoft UV.HeatMaxwell
def slash (x : V) := diracSlash (WithLp.toLp 2 x)
def trace (x y z t : V) := Matrix.trace (slash x*slash y*slash z*slash t)

theorem dot_inner (x y : V) :
    ⟪(WithLp.toLp 2 x:DiracMomentum),WithLp.toLp 2 y⟫=dot x y := by
  simp [dot,PiLp.inner_apply,RCLike.inner_apply,mul_comm]

theorem pair (x y z t : V) : trace x y z t+trace y x z t =
    ((8*dot x y*dot z t:ℝ):ℂ) := by
  unfold trace slash
  rw [←Matrix.trace_add,←add_mul,←add_mul,wilson_slash_anticommutator,
    smul_mul_assoc,one_mul,smul_mul_assoc,Matrix.trace_smul,heat_slash_pair,dot_inner,dot_inner,
    smul_eq_mul]
  push_cast
  ring

theorem rotate (x y z t : V) : trace x y z t=trace t x y z := by
  rw [trace,Matrix.trace_mul_comm]
  simp only [trace,mul_assoc]

theorem dot_comm (x y : V) : dot x y = dot y x := by simp [dot,mul_comm]
def ordered (x y z t : V) := 4*(dot x y*dot z t-dot x z*dot y t+dot x t*dot y z)
theorem clifford (x y z t : V) : trace x y z t=(ordered x y z t:ℂ) := by
  have e₁ := pair x y z t
  have e₂ := pair x z t y
  have e₃ := pair x t y z
  rw [rotate x z t y,rotate z x t y,dot_comm t y] at e₂
  rw [rotate x t y z,rotate z x t y,←rotate x y z t] at e₃
  unfold ordered
  push_cast at e₁ e₂ e₃ ⊢
  linear_combination (1/2:ℂ)*e₁-(1/2:ℂ)*e₂+(1/2:ℂ)*e₃

end UV.ClosedSquare
