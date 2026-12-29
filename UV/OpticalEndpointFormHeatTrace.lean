import UV.OpticalEndpointFormHeatInvoice
import UV.OpticalEndpointFormMeanColumn

/-! The actual scalar Wilson kernel obeys both inequalities of the Hilbert–Schmidt display, uniformly in the sampled Maxwell field. -/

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

theorem powerBound_i {X:Type} [MeasurableSpace X] (ν:Measure X) [IsFiniteMeasure ν]
    (f:X→ℂ) (m:Integrable f ν) (C:ℝ) (L:∀ x,‖f x‖≤C):
    Integrable (fun z=>‖f z‖^2) ν:=by
  have hm:AEStronglyMeasurable (fun z=>‖f z‖^2) ν:=m.norm.aestronglyMeasurable.pow 2
  refine (integrable_const (μ:=ν) (C^2)).mono' hm ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (L x) 2

include unit b in
theorem chord_squared (w:Waves):Integrable (fun z=>‖chord M e r w z‖^2) (cellPair M):=by
  obtain ⟨C,L⟩:=chord_bound M e b unit r
  exact powerBound_i (cellPair M) (chord M e r w)
    ((chord_full M e b unit r).2 w) C (L w)

include unit b in
theorem chord_inner (w:Waves) (x:Spatial) (hx:x∈M.cell)
    (hi:Integrable (fun y=>‖chord M e r w (x,y)‖^2) M.cellLaw):
    (∫ y,‖chord M e r w (x,y)‖^2 ∂M.cellLaw)≤
      (∑' k,M.modeGauss (M.spread (clamp r)) k^2)/M.cellSize:=by
  obtain ⟨D,_,a⟩:=M.image_price
  have d:=(squareEnvelope M r x (a _ (clamp_mem r) x hx)).1
  refine le_trans (b:=∫ y,M.images (M.spread (clamp r)) x y^2 ∂M.cellLaw) ?_ ?_
  · apply integral_mono_ae hi d
    filter_upwards [ae_restrict_mem M.cell_m] with y hy
    have v:=M.images_abs (fixed M r) (connection M (r,w)) e M.T x y
    rw [unit,abs_one,one_mul] at v
    change ‖chord M e r w (x,y)‖^2≤_
    rw [chord_image M e b r w x y hx hy]
    exact pow_le_pow_left₀ (norm_nonneg _) v _
  rw [le_div_iff₀ M.cellSize_pos,mul_comm]
  exact (gauss_parseval M unit (fixed M r) M.T x).ge

include unit b in
theorem chord_hs (w:Waves) (h:r∈interval):
    (∫ z,‖chord M e r w z‖^2 ∂cellPair M)≤∑' k,M.modeGauss (M.spread r) k^2:=by
  have i:=chord_squared M e b unit r w
  let S:=∑' k,M.modeGauss (M.spread (clamp r)) k^2
  have k:(∫ z,‖chord M e r w z‖^2 ∂cellPair M)≤∫ _x,S/M.cellSize ∂M.cellLaw:=by
    rw [integral_prod _ i]
    apply integral_mono_ae i.integral_prod_left (integrable_const (S/M.cellSize))
    filter_upwards [ae_restrict_mem M.cell_m,i.prod_right_ae] with x hx hi
    exact chord_inner M e b unit r w x hx hi
  rw [integral_const,smul_eq_mul,M.cell_volume_eq,mul_div_cancel₀ _ M.cellSize_pos.ne'] at k
  simpa only [S,clamp,if_pos h] using k

theorem scalar_heat_bound (U:Model false) (z:U.E.b=0):
    ∃ C:ℝ,0≤C ∧ ∀ r∈interval,∀ w:Waves,
    let heat:=∑' k,exp (-2*U.κ*r*‖U.momentum k‖^2)
    (∫ u,‖chord (turn U 1) e r w u‖^2 ∂cellPair U)≤heat ∧
      heat≤C*(1+r^(-(3/2:ℝ))):=by
  have l:U.E.α=1:=U.E.sub
  have p:U.E.detPower=3/2:=by norm_num [Exponents.detPower,l,z]
  obtain ⟨C,n,t⟩:=gauss_cost (turn U 1) rfl
  refine ⟨C,n,fun x h w=>?_⟩
  intro heat
  have eq:heat=∑' k,U.modeGauss (U.spread x) k^2:=by
    refine tsum_congr fun k=>?_
    rw [modeGauss,←Real.exp_nat_mul,spread_sq,(U.moving_readout h.1).1]
    congr 1
    push_cast
    ring
  rw [eq]
  refine ⟨chord_hs (turn U 1) e z rfl x w h,(t x h).trans ?_⟩
  change C*x^(-U.E.detPower)≤_
  rw [p]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) n

end Lowest

end UV.WilsonForm
