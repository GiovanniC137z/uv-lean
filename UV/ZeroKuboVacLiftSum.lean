import UV.ZeroKuboVacAllocate

/-! Unfolding for nonnegative functions. No conditional interchange or a priori integrability of the interacting weight is used. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {n : ℕ} {R : ℝ}

def carry (R : ℝ) (z : Step) :=
  winding.symm (-(twoBandCellIndex (side R) (side R) (side R) z.2))

theorem reduce_shift (R : ℝ) (z : Step) : reduce R z=z+lifts R (carry R z) := by
  rw [lift_coe,carry,Equiv.apply_symm_apply]
  exact Prod.ext (add_zero _).symm rfl

def translate (R : ℝ) (h : Fin n → Wind) (d : Walk n) : Walk n :=
  fun i => d i+lifts R (h i)

theorem translate_cont (R : ℝ) (h : Fin n → Wind) :
    Continuous (translate R h) := by unfold translate;fun_prop

theorem carry_sum (R : ℝ) (G : Walk n → ℝ≥0∞) (z : Step) (v : Walk n) :
    (∑' h, G (translate R h (raw z v))) = ∑' h, G (translate R h (short R z v)) := by
  let r := fun i => carry R (raw z v i)
  rw [←(Equiv.addLeft r).tsum_eq]
  apply tsum_congr
  intro h
  apply congrArg G
  funext i
  change raw z v i+lifts R (r i+h i)=reduce R (raw z v i)+lifts R (h i)
  rw [map_add,reduce_shift,←add_assoc]

theorem free_lifts (hr : 0<R) (z : Step) {G : Walk n → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ v, ∑' h,G (translate R h (raw z v)) ∂traceLaw (full R) n) = ∫⁻ d,G d := by
  have hm (h) : Measurable (fun v => G (translate R h v)) :=
    hG.comp (translate_cont R h).measurable
  have hm' : Measurable (fun v => ∑' h,G (translate R h v)) := Measurable.ennreal_tsum hm
  simp_rw [carry_sum R G z]
  rw [(short_law hr n z).lintegral_comp hm',lintegral_tsum (fun h => (hm h).aemeasurable)]
  exact unfold_lifts hr G

theorem free_ring (hr : 0<R) (z : Step) {F : Walk (n+1) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v,∑' w,F (cycle R w (rootJoin z v)) ∂traceLaw (full R) n) =
      ∑' w,∫⁻ d,F (ringWalk R w d) := by
  have hm (k) : Measurable (fun v : Walk n => F (cycle R (allocation n k) (rootJoin z v))) :=
    hF.comp ((cycle_cont ..).comp ((join_cont n).comp
      (continuous_const.prodMk continuous_id))).measurable
  have he (v : Walk n) :
      (∑' w,F (cycle R w (rootJoin z v))) =
      (∑' k,F (cycle R (allocation n k) (rootJoin z v))) :=
    ((allocation n).tsum_eq _).symm
  simp_rw [he]
  rw [lintegral_tsum (fun k => (hm k).aemeasurable),
    ENNReal.tsum_prod (f:=fun w h => ∫⁻ v,F (cycle R (allocation n (w,h)) (rootJoin z v))
      ∂traceLaw (full R) n)]
  apply tsum_congr
  intro w
  rw [←lintegral_tsum (fun h => (hm (w,h)).aemeasurable)]
  simp_rw [allocate]
  exact free_lifts hr z (G:=fun d => F (ringWalk R w d)) (hF.comp (ring_cont R w).measurable)

end UV.SlabPhoton.Vacuum
