import UV.PairPlaneFrameSphere

/-! A transverse formal series with coefficients continuous on radius and angular data. Evaluation is a ring homomorphism into the original ray algebra. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Diagonal.Screen

set_option maxHeartbeats 1500000

open UV.SectorPlane
local notation "Q" => OSFourSpace

variable {Z : Type} [TopologicalSpace Z]

abbrev Response (Z : Type) [TopologicalSpace Z] := Matrix (Fin 3) (Fin 3) C(ℝ × Z,ℂ)

def atAngle (z : Z) : C(ℝ × Z,ℂ) →+* RayValue where
  toFun f := ⟨fun r => f (r,z), (f.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def sliceAt (z : Z) : Response Z →+* Transverse := (atAngle z).mapMatrix

theorem sliceAt_apply (z : Z) (A : Response Z) (i j : Fin 3) (r : ℝ) :
    (sliceAt z A i j).val r = A i j (r,z) := rfl

variable (F : ℕ → Response Z)

def series : PowerSeries (Response Z) :=
  PowerSeries.mk (fun n => if n = 0 then 1 else F n)

def resolvent := PowerSeries.invOfUnit (series F) 1

theorem tree :
    PowerSeries.constantCoeff (series F) = 1 := by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,series,PowerSeries.coeff_mk,if_pos rfl]

theorem inverse :
    series F * resolvent F = 1 ∧ resolvent F * series F = 1 ∧
      PowerSeries.constantCoeff (resolvent F) = 1 :=
  ⟨PowerSeries.mul_invOfUnit _ 1 (tree F),PowerSeries.invOfUnit_mul _ 1 (tree F),
    by simp [resolvent]⟩

def slice (z : Z) (n : ℕ) := sliceAt z (F n)

theorem series_slice (z : Z) :
    PowerSeries.map (sliceAt z) (series F) = treeSeries (slice F z) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map,series,treeSeries,PowerSeries.coeff_mk,PowerSeries.coeff_mk]
  by_cases h : n = 0
  · rw [if_pos h,if_pos h,map_one]
  rw [if_neg h,if_neg h]
  rfl

theorem resolvent_slice (z : Z) :
    PowerSeries.map (sliceAt z) (resolvent F) = inverseSeries (slice F z) := by
  refine left_inv_eq_right_inv ?_ (formal_inverse (slice F z)).1
  rw [←series_slice,←map_mul,(inverse F).2.1,map_one]

def residue (n : ℕ) : Response Z := PowerSeries.coeff n (resolvent F)

theorem residue_zero : residue F 0 = 1 := by
  rw [residue, PowerSeries.coeff_zero_eq_constantCoeff_apply,(inverse F).2.2]

theorem residue_slice (z : Z) (n : ℕ) (i j : Fin 3) (r : ℝ) :
    (diagonalResidue (slice F z) n i j).val r = residue F n i j (r,z) := by
  rw [diagonalResidue,←resolvent_slice,PowerSeries.coeff_map]
  rfl

theorem uniform_pole [CompactSpace Z] (n : ℕ) (i j : Fin 3) :
    TendstoUniformly (fun r : ℝ => fun z => (r:ℂ)^2*transversePole (slice F z) n i j r)
      (fun z => residue F n i j (0,z)) (𝓝[>] 0) := by
  refine uniform_agree (residue F n i j) _ (fun r hr z => ?_)
  rw [transversePole,residue_slice,mul_div_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne'))]

end UV.PairPlane.Diagonal.Screen
