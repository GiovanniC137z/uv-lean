import UV.OpticalEndpointLightOddGap

/-! Bounded occupation multipliers approximate the square root of the number operator plus one. Adjacent amplitudes differ by at most two uniformly in the truncation. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Mode
variable {V Z H:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M:Mode V Z)

def weight (N n:ℕ):=amp (min (n+1) N)
theorem weight_bds (N n:ℕ):0≤weight N n ∧ weight N n≤amp N ∧ weight N n≤amp (n+1):=by
  exact ⟨amp_nn _,Real.sqrt_le_sqrt (Nat.cast_le.mpr (min_le_right ..)),
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (min_le_left ..))⟩
theorem weight_gap (N n:ℕ):(weight N (n-1)-weight N (n+1))^2≤4:=by
  have h:=weight_bds N (n-1)
  have p:=weight_bds N (n+1)
  have a:weight N (n-1)^2≤weight N (n+1)^2:=by
    rw [weight,weight,amp_sq,amp_sq]
    exact Nat.cast_le.mpr (by omega)
  have z:weight N (n+1)^2≤weight N (n-1)^2+2:=by
    rw [weight,weight,amp_sq,amp_sq]
    exact_mod_cast (by omega:min (n+1+1) N≤min (n-1+1) N+2)
  nlinarith only [a,z,h.1,p.1,mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ h.1 p.1).mp a) h.1]

def cut (N:ℕ) (x:M.D):M.D:=by
  let y:Ladder V:=⟨fun i=>(weight N i:ℂ) • x.val i,seq_of_sum _ <|
    ((squares x.val).summable.mul_left (amp N^2)).of_nonneg_of_le (fun _=>sq_nonneg _) (fun n=>by
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (weight_bds N n).1,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (weight_bds N n).1 (weight_bds N n).2.1 2)
        (sq_nonneg _))⟩
  refine ⟨y,((M.occupation x).mul_left (amp N^2)).of_nonneg_of_le
    (fun n=>mul_nonneg (Nat.cast_nonneg _) (sq_nonneg ‖M.J (y n)‖)) fun i=>?_⟩
  change (i:ℝ)*‖M.J ((weight N i:ℂ) • x.val i)‖^2≤_
  rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (weight_bds N i).1,
    mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (weight_bds N i).1 (weight_bds N i).2.1 2)
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

theorem cut_val (N:ℕ) (x:M.D) (i:ℕ):(M.cut N x).val i=(weight N i:ℂ) • x.val i:=rfl
theorem cut_base (N:ℕ) (x:M.D) (i:ℕ):M.base (M.cut N x) i=(weight N i:ℂ) • M.base x i:=by
  rw [base_at,cut_val,map_smul];rfl
theorem cut_lower (N:ℕ) (x:M.D) (i:ℕ):M.lower (M.cut N x) i=(weight N (i+1):ℂ) • M.lower x i:=by
  change dec (M.base (M.cut N x)) i=_
  rw [dec,cut_base,smul_comm];rfl
theorem cut_dn (N:ℕ) (x:M.D) (i:ℕ):M.dn (M.cut N x) i=(weight N (i+1):ℂ) • M.dn x i:=by
  rw [dn,image_at,cut_lower,map_smul];rfl
theorem cut_up (N:ℕ) (x:M.D) (i:ℕ):M.up (M.cut N x) i=(weight N (i-1):ℂ) • M.up x i:=by
  rw [up_at,inc,F,cut_base,map_smul,smul_comm,up_at,inc,F]

end Mode

end UV.RadialLight
