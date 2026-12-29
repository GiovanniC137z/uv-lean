import UV.MagneticConversionShell

/-! The maximal free square-root multiplier, with all species present. Its closedness requires no bounded-energy cutoff. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss
local notation "S" => Spatial
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
local notation "X" => Lp ℂ 2 μ
namespace Free
variable (F:Free μ)

theorem lp_sq {α V:Type} [MeasurableSpace α] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {ν:Measure α} (v:Lp V 2 ν): ‖v‖^2=∫ x,‖v x‖^2 ∂ν:=by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),L2.inner_def,←integral_re (L2.integrable_inner ..)]
  exact integral_congr_ae (.of_forall fun x=>(norm_sq_eq_re_inner (𝕜:=ℂ) _).symm)

def Root (v z:X):Prop:=⇑z=ᵐ[μ] fun x=>(√(F.E x):ℂ)*v x

theorem root_zero : F.Root 0 0:=by
  filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x e
  rw [e,Pi.zero_apply,mul_zero]

theorem Root.unique {F:Free μ} {v z w:X} (h:F.Root v z) (g:F.Root v w):z=w:=Lp.ext (h.trans g.symm)

theorem Root.add {F:Free μ} {v z u w:X} (h:F.Root v z) (g:F.Root u w):F.Root (v+u) (z+w):=by
  filter_upwards [h,g,Lp.coeFn_add v u,Lp.coeFn_add z w] with x a b d e
  rw [d,e,Pi.add_apply,Pi.add_apply,a,b,mul_add]

theorem Root.smul {F:Free μ} {v z:X} (h:F.Root v z) (r:ℂ):F.Root (r • v) (r • z):=by
  filter_upwards [h,Lp.coeFn_smul r v,Lp.coeFn_smul r z] with x a d e
  simp [a,d,e,mul_left_comm]

theorem Root.move {F:Free μ} {v z:X} (h:F.Root v z) (c:S):F.Root (F.U c v) (F.U c z):=by
  filter_upwards [h,F.U_ae c v,F.U_ae c z] with x a d e
  simp [a,d,e,mul_left_comm]

theorem root_limit {u z:ℕ→X} {v w:X} (h:Tendsto u atTop (𝓝 v)) (g:Tendsto z atTop (𝓝 w))
    (e:∀ n,F.Root (u n) (z n)):F.Root v w:=by
  obtain ⟨s,sm,b⟩:=(tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  obtain ⟨t,tm,a⟩:=(tendstoInMeasure_of_tendsto_Lp (g.comp sm.tendsto_atTop)).exists_seq_tendsto_ae
  have k:∀ᵐ x ∂μ,∀ n,z n x=(√(F.E x):ℂ)*u n x:=ae_all_iff.mpr e
  filter_upwards [k,b,a] with x ex q p
  change Tendsto (fun n=>z (s (t n)) x) atTop (𝓝 (w x)) at p
  simp_rw [ex] at p
  exact tendsto_nhds_unique p (tendsto_const_nhds.mul (q.comp tm.tendsto_atTop))

end Free
end UV.Conversion
