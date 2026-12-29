import UV.OpticalEndpointFormVacuumKernel

/-! Strict Gaussian expectation of the normalized constant Fourier coefficient. Fubini is justified on the actual product of the photon and two spatial cell laws. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band
open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder Decay
variable {cal:Bool} (M:Model cal) (d:Chart) (j:ℤ) (e:ℝ) {n:ℕ}
open UV.FixedShell UV.OpticalMoment.AllStrength SlabKernel
variable (b:M.E.b=0) (unit:M.g=1) (r:ℝ)

theorem re_integral_strict {X:Type} [MeasurableSpace X] {μ:Measure X} [NeZero μ]
    {f:X→ℂ} (a:Integrable f μ) (h:∀ᵐ x ∂μ,0<(f x).re):0<(∫ x,f x ∂μ).re:=by
  rw [←RCLike.re_eq_complex_re,←integral_re a]
  have k:∀ᵐ x ∂μ,0≤(f x).re:=h.mono fun _ v=>v.le
  refine (integral_nonneg_of_ae k).lt_of_ne ?_
  intro m
  have l:=(integral_eq_zero_iff_of_nonneg_ae k a.re).mp m.symm
  obtain ⟨_,v,t⟩:=(h.and l).exists
  exact v.ne' t

theorem cell_pair_ne:NeZero (cellPair M):=by
  have k:(cellPair M).real univ≠0:=by
    rw [cellPair,←univ_prod_univ,measureReal_prod_prod,M.cell_volume_eq]
    exact (mul_pos M.cellSize_pos M.cellSize_pos).ne'
  exact ⟨Measure.measure_univ_ne_zero.mp (ENNReal.toReal_ne_zero.mp k).1⟩

include b unit
theorem chord_full:
    Integrable (Function.uncurry (chord M e r)) ((white MaxwellMode).prod (cellPair M)) ∧
      ∀ w,Integrable (chord M e r w) (cellPair M):=by
  obtain ⟨C,u⟩:=chord_bound M e b unit r
  exact ⟨(integrable_const C).mono' (chord_m M e r).aestronglyMeasurable
    (.of_forall fun _=>u _ _),fun w=>(integrable_const C).mono'
      ((chord_m M e r).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (.of_forall fun _=>u _ _)⟩

theorem mean_column (s:M.E.detPower<2):
    0<(∫ w,(physicalLink M s e one_unit).val r w zeroMode zeroMode ∂white MaxwellMode).re:=by
  obtain ⟨q,k⟩:=chord_full M e b unit r
  have eq (w:Waves):(physicalLink M s e one_unit).val r w zeroMode zeroMode=
      (∫ z,chord M e r w z ∂cellPair M)/(M.cellSize:ℂ):=by
    rw [physical_columns,show (zeroMode.1,-zeroMode.2)=zeroMode from by simp [zeroMode],
      integral_prod _ (k w)]
    exact constant_entry M _
  simp_rw [eq]
  rw [integral_div,integral_integral_swap q,div_eq_mul_inv,←Complex.ofReal_inv,mul_comm,
    Complex.re_ofReal_mul]
  letI:=cell_pair_ne M
  apply mul_pos (inv_pos.mpr M.cellSize_pos)
  apply re_integral_strict q.integral_prod_right
  have a:∀ᵐ x ∂M.cellLaw,x∈M.cell:=ae_restrict_mem M.cell_m
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae a,Measure.quasiMeasurePreserving_snd.ae a] with z x y
  exact chord_positive M e b unit r z x y

end Lowest

end UV.WilsonForm
