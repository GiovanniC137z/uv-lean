import UV.HeatLinkCoverConvolution
import UV.HeatLinkCoverRight
import UV.HeatLinkCoverWinding

/-! Summing the cover equation gives the actual inverse on the torus. The identity component stays separate from the continuous image sum. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Cover

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ComplexInnerProductSpace
open Periodic
local notation "μ₀" => (volume.prod (Measure.count : Measure (Fin 4)) : Measure SpinPoint)
local notation "H₀" => Lp ℂ 2 μ₀
variable {b : Frame} {a m v η : ℝ} {A : V → V}
variable (ha : 0<a) (e : ℝ) (hA : Continuous A)
variable (hp : LatticePeriodic b A) (hv : 0<v)

open SlabKernel
variable (hb : Spaced b)

theorem full_image (x y : SpinPoint) :
    (wilson ha e hA).image b x y = (fullKernel b ha e hA).val x y := by
  change _ = endpointSpin b a e A x.1 y.1 (x.2,y.2)
  rw [entry_sum b ha,Radial.image_def]
  apply tsum_congr
  intro w
  rw [←add_sub_assoc]
  rfl

def summed := (remainder ha e hA hp v hv le_rfl).cell hb

include hb in
theorem summed_limit (x y : SpinPoint) :
    HasSum (fun w : Net b => L ha e hA hp hv x (slide w y))
      ((summed ha e hA hp hv hb).val x y) :=
  (remainder ha e hA hp v hv le_rfl).has_image hb x y

theorem torus_eq (x y : SpinPoint) :
    (v:ℂ) * (summed ha e hA hp hv hb).val x y +
      ((v⁻¹:ℝ):ℂ) * (fullKernel b ha e hA).val x y +
      (sew (spinVolume b) (fullKernel b ha e hA) (summed ha e hA hp hv hb)).val x y = 0 := by
  let K := wilson ha e hA
  let H := remainder ha e hA hp v hv le_rfl
  have s := (((H.has_image hb x y).mul_left (v:ℂ)).add
    ((K.has_image hb x y).mul_left ((v⁻¹:ℝ):ℂ))).add
    (K.convolution hb H x y (simultaneous ha e hA hp hv))
  have z : (v:ℂ)*H.image b x y + ((v⁻¹:ℝ):ℂ)*K.image b x y +
      (∫ t,K.image b x t * H.image b t y ∂spinVolume b) = 0 := by
    have g : HasSum (fun _ : Net b => (0:ℂ)) _ := s.congr_fun fun w =>
      ((hop ha e hA).pointwise (anti ha e hA hp) hv x (slide w y)).symm
    exact g.unique hasSum_zero
  simp only [K,full_image] at z
  exact z

theorem torus (f : SpinSpace b) :
    massiveInverse hv (full_skew ha e hA hp) f =
      v⁻¹ • f + operator (spinVolume b) (summed ha e hA hp hv hb) f :=
  resolved (fullKernel b ha e hA) (summed ha e hA hp hv hb)
    hv (full_skew ha e hA hp) (torus_eq ha e hA hp hv hb) f

include hb in
theorem torus_kernel (f : SpinSpace b) :
    (massiveInverse hv (full_skew ha e hA hp) f : SpinPoint → ℂ) =ᵐ[spinVolume b]
      fun x => v⁻¹ • f x +
        ∫ y,(∑' w : Net b,L ha e hA hp hv x (slide w y)) * f y ∂spinVolume b := by
  rw [torus ha e hA hp hv hb f]
  let J := summed ha e hA hp hv hb
  filter_upwards [Lp.coeFn_add (v⁻¹ • f) (operator (spinVolume b) J f),
    Lp.coeFn_smul v⁻¹ f,operator_coe (spinVolume b) J f] with x hx hs he
  change (v⁻¹ • f + operator (spinVolume b) J f) x = _
  rw [hx,Pi.add_apply,hs,Pi.smul_apply,he]
  rfl

end UV.SlabPhoton.Cover
