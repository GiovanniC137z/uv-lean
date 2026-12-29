import UV.CriticalWilsonRegular

/-! The partition is a real mass at least one. Division uses the full vacuum after averaging the same radial sample and transverse background exactly once. -/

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
namespace Chords
variable (B:Chords) {l:ℕ} (v w:Fin l→SpinSpace B.D.basis)
variable (G:Ground)
local notation "μ" => commonGaussian 4
local notation "ν" => (volume:Measure DepthPoint)
variable {J:Sample→ℂ} (h:Insert J)

def vacuum (e:ℝ):ℂ:=B.value (l:=0) Fin.elim0 Fin.elim0 G (fun _=>1) e
def jointMass (e:ℝ) (z:DepthPoint × Sample):=G.rho z.1*B.det z.1 z.2 e
def normalized (J:Sample→ℂ) (e:ℝ):=B.value v w G J e/B.vacuum G e

theorem mass_eq (e:ℝ) (z:DepthPoint × Sample):
    B.integrand (l:=0) Fin.elim0 Fin.elim0 G (fun _=>1) 0 e z= (B.jointMass G e z:ℂ):=by
  simp [integrand,priced,raw_empty,jointMass,Complex.real_smul]

theorem partition (a:B.Admitted G) (e:ℝ):
    Integrable (B.jointMass G e) totalLaw ∧
    B.vacuum G e = ((∫ z,B.jointMass G e z ∂totalLaw:ℝ):ℂ) ∧
    1≤∫ z,B.jointMass G e z ∂totalLaw:=by
  have f:=B.actual (l:=0) Fin.elim0 Fin.elim0 G (constant_insert 1)
    (B.bound_two _ _ G a 0 (by decide)) e
  obtain ⟨i,_,k⟩:=f
  rw [derivative_zero,native] at k
  simp_rw [B.mass_eq,integral_complex_ofReal] at k
  have p:Integrable (B.jointMass G e) totalLaw:=by
    rw [funext (B.mass_eq G e)] at i
    simpa only [Complex.ofReal_re] using i.re
  refine ⟨p,k,?_⟩
  have l (z:DepthPoint × Sample):G.rho z.1≤B.jointMass G e z:=
    le_mul_of_one_le_right (rho_nn _ _) (B.det_one _ _ e)
  have w:=integral_mono (G.integrable.comp_fst μ) p l
  rw [integral_fun_fst,G.mass] at w
  simpa using w

theorem nonzero (a:B.Admitted G) (e:ℝ): B.vacuum G e≠0:=by
  obtain ⟨_,h,l⟩:=B.partition G a e
  rw [h]
  exact Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le l).ne'

theorem denominator (a:B.Admitted G) (e:ℝ): 1≤‖B.vacuum G e‖:=by
  obtain ⟨_,h,l⟩:=B.partition G a e
  rw [h,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans l)]
  exact l

include h
theorem normalized_twice (a:B.Admitted G):ContDiff ℝ 2 (B.normalized v w G J):=by
  unfold normalized
  simp only [div_eq_mul_inv]
  exact (B.twice v w G h a).1.mul ((B.twice (l:=0) Fin.elim0 Fin.elim0 G
    (constant_insert 1) a).1.inv (B.nonzero G a))
theorem normalized_smooth (a:B.SmoothRange G):ContDiff ℝ ∞ (B.normalized v w G J):=by
  unfold normalized
  simp only [div_eq_mul_inv]
  exact (B.all_orders v w G h a).1.mul ((B.all_orders (l:=0) Fin.elim0 Fin.elim0 G
    (constant_insert 1) a).1.inv (B.nonzero G a.admits))

end Chords
end UV.CriticalWilson
