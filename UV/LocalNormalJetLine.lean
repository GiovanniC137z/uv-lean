import UV.LocalNormalMajorant
import UV.LocalNormalAdd

/-! Exact heat integrals for the numerator entries of the Dirac multiplier. The lapse is the sum from both endpoints and can be arbitrarily small. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
namespace Clock
variable (c:Clock)
local notation "R" => (ℝ × ℝ)

def piece (j:Jet) (m d:ℝ) (z:S) (t:ℝ):ℂ:=
  ∫ r:R,(rate m d r:ℂ)*(j.K z (t+shift d r):ℂ) ∂c.measure

theorem piece_m (j:Jet) {α:Type} [MeasurableSpace α] (m:ℝ) {d t:α→ℝ} {z:α→S}
    (a:Measurable d) (b:Measurable z) (u:Measurable t):
    Measurable (fun x=>c.piece j m (d x) (z x) (t x)):=by
  have h:Measurable (fun x:α × R=>(rate m (d x.1) x.2:ℂ)*
      (j.K (z x.1) (t x.1+shift (d x.1) x.2):ℂ)):=by
    apply Measurable.mul
    · unfold rate shift;fun_prop
    exact Complex.measurable_ofReal.comp (j.measurable_K (b.comp measurable_fst)
      (by unfold shift;fun_prop))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

def fee (m d:ℝ) (N:ℕ) (r:R):ℂ:=(rate m d r*(1+shift d r)^(N+1):ℝ)

theorem unscale (j:Jet) (m d:ℝ) (N:ℕ) (z:S) (t:ℝ):
    ((1+‖z‖)^N:ℝ)*c.piece j m d z t=
    ∫ r:R,fee m d N r*(j.liftK N (shift d r) z t:ℂ) ∂c.measure:=by
  rw [piece,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  rw [fee,Jet.liftK,abs_of_nonneg (pos d r),←Complex.ofReal_mul,
    ←Complex.ofReal_mul,←Complex.ofReal_mul]
  congr 1
  have h:=pos d r
  field_simp

theorem piece_tame (j:Jet) {ι α:Type} [Fintype ι] {u:Sample ι→ℝ} (a:Window u)
    {m:ℝ} (p:0<m) (N:ℕ) (d:α→ℝ) (z:α→S):
    Tame (fun y x=>((1+‖z y‖)^N:ℝ)*c.piece j m (d y) (z y) (u x)):=by
  obtain ⟨W,w,l,e⟩:=c.major p (N+1)
  simp_rw [unscale]
  refine tame_integral (w:=fun y r=>fee m (d y) N r)
    (j.lift_tame a N (fun y:α × R=>shift (d y.1) y.2) (fun y=>z y.1))
    w l (fun _=>by unfold fee rate shift;fun_prop) ?_ ?_
  · intro y r
    dsimp only [fee]
    have h:0≤rate m (d y) r:=(exp_pos _).le
    rw [Complex.norm_real,Real.norm_of_nonneg (mul_nonneg h
      (pow_nonneg (add_nonneg zero_le_one (pos ..)) _))]
    exact e _ _
  intro y
  dsimp only [Jet.liftK]
  apply Complex.measurable_ofReal.comp
  apply Measurable.mul
  · unfold shift;fun_prop
  exact j.measurable_K measurable_const ((a.meas.comp measurable_fst).add
    (by unfold shift; fun_prop))

end Clock
end UV.LocalNormal
