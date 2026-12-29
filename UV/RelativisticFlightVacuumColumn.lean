import UV.RelativisticFlightVacuumAction

/-! Identify the particle–hole matrix of the real-charge Hamiltonian at zero charge with the exact unmarked Fourier entries of the graph expansion, including normalization and the opposite hole label. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open UV.FixedShell UV.OpticalMoment.AllStrength UV.OpticalMoment.Clifford
open UV.NeutralTipPair SlabKernel
section
variable {cal:Bool} (M:OpticalMoment.Model cal) {n:ℕ} (u:SpinFrame n)

variable (r:ℝ) (w:Waves)

theorem bare_column (hr:r∈Ioc (0:ℝ) 1) (v i:Mode n):
    ⟪modeVec M u i,operator M.meshLaw (kernel0 M r w) (modeVec M u v)⟫=
      if i.2=v.2 then compress u (bare M r (M.momentum v.2)) i.1 v.1 else 0:=by
  let F:=fun x=>basisTone M v.2 x*conj (basisTone M i.2 x)
  let G:=fun a=>(∑ b,bare M r (M.momentum v.2) a b*u v.1 b)*conj (u i.1 a)
  have t:∀ᵐ x ∂M.meshLaw,x.1∈M.cell:=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem M.cell_m)
  have k:(fun x=> (∫ y,(kernel0 M r w).val x y*modeVec M u v y ∂M.meshLaw)*
      conj (modeVec M u i x))=ᵐ[M.meshLaw] fun x=>F x.1*G x.2:=by
    filter_upwards [t,(mode_mem M u i).coeFn_toLp] with x hx a
    obtain ⟨x,b⟩:=x
    rw [mode_action_closed M u r w hr v hx b,modeVec,a,modeFn,map_mul]
    unfold F G
    ring
  rw [Lowest.matrix_entry,integral_congr_ae k,integral_prod_mul F G,integral_count]
  unfold F G compress
  rw [wave_inner]
  split <;>simp

end

variable (M:OpticalMoment.Model) {n:ℕ} (u:SpinFrame n)

variable (r:ℝ) (w:Waves)

theorem column (hr:r∈interval) (v i:Mode n):
    ⟪modeVec M u i,operator M.meshLaw (kernel0 M r w) (modeVec M u v)⟫=
      if i.2=v.2 then M.originalHop (channel M u) r (M.momentum v.2) i.1 v.1 else 0:=by
  rw [bare_column M u r w ⟨hr.1,hr.2.le⟩ v i,compressed]

theorem same_hop (h:unitFrame u) (hr:r∈interval) (l:ℤ)
    (i j:Fin n) (k m:OpticalMoment.Site):
    (physicalLink M M.E.sub 0 h).val r w (i,k) (j,m)=
      if k= -m then (speciesData M u l).value r (M.momentum k) i j else 0:=by
  refine (column M u r w hr (j,-m) (i,k)).trans ?_
  dsimp only
  by_cases t:k= -m
  · rw [if_pos t,if_pos t,t]; rfl
  rw [if_neg t,if_neg t]

theorem same_symbol (h:unitFrame u) (b:M.bias=0) (l:ℤ)
    (q:M.History) (z:M.inside q.1) {t:ℝ} (ht:t∈Icc (0:ℝ) M.T)
    (a:q.1.val t∈interval) (i j:Fin n) (k:OpticalMoment.Site):
    M.spinAmplitude (speciesData M u l) q k t i j=
      M.shift l q t*(physicalLink M M.E.sub 0 h).val (q.1.val t) w (i,k) (j,-k):=by
  rw [M.spin_read _ (admitted_pair M u l) q z k ht,same_hop M u _ w h a l,
    neg_neg,if_pos rfl,OpticalMoment.Model.charged,b,add_zero]
  rfl

end UV.WilsonForm.FlightVacuum
