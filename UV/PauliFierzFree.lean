import UV.PauliFierzMarks

/-! Pointwise free Hamiltonian and its exact heat action on the common core. Free transfers do not enlarge any configuration majorant. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

def energy (z:Config):=B.M+E z+B.scale*(∑ i,B.p₀ i z^2)
def free (t:ℝ) (f:Wave):Wave:=diag (fun z=>exp (-(max t 0)*B.energy z)) f

theorem energy_nn (z:Config):0≤B.energy z :=
  add_nonneg (add_nonneg B.rest.le (E_nn _)) (mul_nonneg B.scale_pos.le (Finset.sum_nonneg fun _ _=>sq_nonneg _))

theorem energy_m : Measurable B.energy := by
  have m i:Measurable (B.p₀ i):=measurable_const.sub (K_m i)
  exact (measurable_const.add E_m).add (measurable_const.mul
    (Finset.measurable_sum _ fun i _=>(m i).pow_const (2:ℕ)))

theorem energy_perm {y z:Config} (q:y.Perm z):B.energy y=B.energy z:=by
  simp only [energy,p₀,E_perm q,K_perm _ q]

variable {f:Wave} {N:ℕ} {a C:ℝ}

theorem free_major (t:ℝ) (b:Major N a C f): Major N a C (B.free t f) := by
  refine ⟨b.nn,fun z h=>by rw [free,diag,b.zero z h,mul_zero],fun z=>?_⟩
  rw [free,diag,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  refine (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr ?_)).trans (b.bd z)
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right ..)) (B.energy_nn _)

theorem free_test (t:ℝ) (h:Test f):Test (B.free t f):=by
  obtain ⟨m,k,N,a,C,p,b⟩:=h
  refine ⟨(measurable_const.mul B.energy_m).exp.complex_ofReal.mul m,?_,N,a,C,p,B.free_major t b⟩
  intro z y q
  rw [free,diag,diag,B.energy_perm q,k q]

theorem free_zero (f:Wave): B.free 0 f=f:=by funext z;simp [free,diag]

theorem diag_energy (f:Wave) :
    diag B.energy f=(B.M:ℂ) • f+diag E f+
      (B.scale:ℂ) • (∑ i,B.dmark i (B.dmark i f)):=by
  funext z
  simp only [energy,diag,dmark,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,Fin.sum_univ_three]
  ring

theorem energy_test (h:Test f):Test (diag B.energy f):=by
  rw [diag_energy]
  exact ((h.smul _).add (h.diag E_symbol)).add
    ((test_sum _ fun i=>B.dmark_test i (B.dmark_test i h)).smul _)

theorem free_act (h:Test f):
    (B.energy_test h).ket=B.H x 0 h.ket:=by
  rw [H_act]
  simp only [velocity,zero_smul,sub_zero,shift,zero_pow (by norm_num:2≠0),zero_mul,add_zero,
    ←B.dket _ h,←B.dket,DualAction.apply,←ket_sum,←Test.ket_real,←Test.ket_add]
  exact Test.ket_eq _ _ (B.diag_energy _)

end Charge

end UV.PauliFierz
