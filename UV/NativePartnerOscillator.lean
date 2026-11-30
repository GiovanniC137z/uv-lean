import UV.ContinueTwoBandSpectralIntegral
import UV.ThermalPairOscillator
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Pointwise graded cancellation and the physical vacuum-to-one-quantum
current in the manuscript's positive two-oscillator comparison. -/
noncomputable section
namespace UV.PhysicalBoundary.Partner
open Real MeasureTheory Matrix UV.SectorPlane UV.ThermalPair.Oscillator UV.RelativeSoft
open scoped Matrix

def mixing (ω m g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![ω,g;g,m]

/-- The positive normal frequencies of the actual mixing matrix and the
vacuum ordering constant in the stable region, including the double root. -/
theorem stable_frequencies {ω m g : ℝ} (hω : 0<ω) (hm : 0<m) (stable : g^2<ω*m) :
    let M := mixing ω m g
    let low := (ω+m-sqrt ((ω-m)^2+4*g^2))/2
    let high := (ω+m+sqrt ((ω-m)^2+4*g^2))/2
    0<low ∧ 0<high ∧ (∀ s : ℝ, (s • (1:Matrix (Fin 2) (Fin 2) ℝ)-M).det = (s-low)*(s-high)) ∧
      low/2+high/2-M.trace/2=0 := by
  intro M lo hi
  have sq := sq_sqrt (show 0≤(ω-m)^2+4*g^2 by positivity)
  have hsum := add_pos hω hm
  have hlt : sqrt ((ω-m)^2+4*g^2)<ω+m := by
    apply (sq_lt_sq₀ (sqrt_nonneg _) hsum.le).mp
    nlinarith
  refine ⟨div_pos (sub_pos.mpr hlt) (by norm_num),div_pos (add_pos_of_pos_of_nonneg hsum (sqrt_nonneg _)) (by norm_num),?_,?_⟩
  · intro s
    simp [M,mixing,Matrix.det_fin_two,lo,hi]
    nlinarith only [sq]
  · simp [M,mixing,Matrix.trace,Fin.sum_univ_two,lo,hi]
    ring

/-- The physical background enters through A+b in the interaction alone.
This expands half the squared matrix potential minus its free value. -/
theorem probe_interaction (ω m g A x b : ℝ) :
    let z : Fin 2→ℝ := ![A+b,x]
    let V := fun h => (∑ i : Fin 2, ((mixing ω m h).mulVec z i)^2)/2
    V g-V 0 = g*(ω+m)*(A+b)*x + g^2*((A+b)^2+x^2)/2 := by
  intro z V
  simp [V,z,mixing,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  ring

/-- The normalized free one-quantum transition uses the actual oscillator
position on its occupation core and is strictly positive. -/
theorem current_transition {ω m : ℝ} (hω : 0<ω) (hm : 0<m) :
    let vac : Core ℂ := Finsupp.single 0 1
    let J := ((ω+m:ℝ):ℂ) • UV.ThermalPair.Oscillator.position (M:=ℂ) m
    ‖(J vac) 1‖^2 = (ω+m)^2/(2*m) ∧ 0 < ‖(J vac) 1‖^2 := by
  intro vac J
  have eq : (J vac) 1 = ((ω+m:ℝ):ℂ) * ((sqrt (2*m):ℂ)⁻¹) := by
    change ((ω+m:ℝ):ℂ) * (((sqrt (2*m):ℂ)⁻¹) * ((raise vac) (0+1)+(lower vac) 1)) = _
    simp [vac,raise_succ,lower_apply,rootN]
  rw [eq,norm_mul,norm_inv,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (add_pos hω hm).le,
    Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,inv_pow,sq_sqrt (by positivity),←div_eq_mul_inv]
  exact ⟨rfl,by positivity⟩

def line (t ν : ℝ) := (ν^2+t^2)⁻¹

/-- Bosonic bubble plus both local contacts cancels the fermionic
coefficient at every real Euclidean frequency. -/
theorem graded_trace_frequency {ω m : ℝ} (hω : 0<ω) (hm : 0<m) (ν : ℝ) :
    let bos := (line ω ν+line m ν-(ω+m)^2*line ω ν*line m ν)/2
    let ferm := (carrierCauchyKernel ν ω * carrierCauchyKernel ν m).re
    bos = (ν^2-ω*m)*line ω ν*line m ν ∧ bos+ferm=0 := by
  intro bos ferm
  have p : 0<ν^2+ω^2 := by positivity
  have q : 0<ν^2+m^2 := by positivity
  have B : bos=(ν^2-ω*m)*line ω ν*line m ν := by
    dsimp [bos,line]
    field_simp [p.ne',q.ne']
    ring
  refine ⟨B,?_⟩
  rw [B]
  simp only [ferm,Complex.mul_re,carrierCauchyKernel_re,carrierCauchyKernel_im,line]
  ring

/-- Integrating the two physical probe ports before adjoining the second
contact gives exactly −1/(4m). Both pieces are separately integrable. -/
theorem probe_sewing {ω m : ℝ} (hω : 0<ω) (hm : 0<m) :
    let B := fun ν => line ω ν*(1-(ω+m)^2*line m ν)/(4*π)
    let C := fun ν => line m ν/(4*π)
    Integrable B ∧ Integrable C ∧ (∫ ν,B ν) = -(4*m)⁻¹ ∧ (∫ ν,C ν)=(4*m)⁻¹ := by
  intro B C
  have single (t : ℝ) (ht : 0<t) : Integrable (line t) ∧ (∫ ν,line t ν)=π/t := by
    simpa only [twoBand_frequency_bound_sq,line] using twoBand_frequency_integral ht
  let W := fun ν => line ω ν*line m ν
  have pair := twoBand_cauchy_convolution hω hm 0
  simp only [add_zero,zero_pow (by decide : (2:ℕ)≠0),one_div,_root_.mul_inv_rev] at pair
  have hp : Integrable W ∧ (∫ ν,W ν) = π*(ω+m)/(ω*m*(ω+m)^2) := by
    simpa only [W,line,mul_comm] using pair
  have dist : B = fun ν => (line ω ν-(ω+m)^2*W ν)/(4*π) := by funext ν; dsimp [B,W]; ring
  rw [dist]
  refine ⟨((single ω hω).1.sub (hp.1.const_mul _)).div_const _,(single m hm).1.div_const _,?_,?_⟩
  · rw [integral_div,integral_sub (single ω hω).1 (hp.1.const_mul _),integral_const_mul,(single ω hω).2,hp.2]
    field_simp [hω.ne',hm.ne',(add_pos hω hm).ne',pi_ne_zero]
    ring
  · dsimp only [C]
    rw [integral_div,(single m hm).2]
    field_simp [hm.ne',pi_ne_zero]

/-- The norm-squared determinant identity at every real frequency holds
also where the two positive eigenfrequencies coincide. -/
theorem partner_determinants (ω m g ν : ℝ) :
    let M := mixing ω m g
    let Z : Matrix (Fin 2) (Fin 2) ℂ := (Complex.I*(ν:ℂ)) • 1 + M.map Complex.ofReal
    Complex.normSq Z.det = ((ν^2) • (1:Matrix (Fin 2) (Fin 2) ℝ)+M*M).det := by
  intro M Z
  simp [Z,M,mixing,Matrix.det_fin_two,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]
  ring

end UV.PhysicalBoundary.Partner
