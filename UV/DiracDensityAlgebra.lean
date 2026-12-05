import UV.ContinueSourceReviewClassicalPacket
import UV.ContinueWilsonSpinRotation
import UV.DiracCrossedMark

/-! Opposite spatial translations of the charged density. The clock and the
spatial momentum are those of the selected sector plane. The four normalized
Clifford coefficients encode the mass and spatial momentum in a spin matrix. -/
noncomputable section
namespace UV.DiracTransfer
open UV.SectorPlane UV.FurtherOptical Matrix
open scoped Matrix RealInnerProductSpace

private theorem free_coeff_inner {m : ℝ} (hm : 0<m) (p k : Spatial) :
    ⟪coefficients m 0 p,coefficients m 0 k⟫ =
      (m^2+⟪p,k⟫)/(energy m p*energy m k) := by
  have diag (x : Spatial) : FurtherOptical.diagonal m 0 x=m := by
    simp [FurtherOptical.diagonal,energy_sq,attenuation,Real.sqrt_sq hm.le]
  rw [PiLp.inner_apply,Fin.sum_univ_succ]
  change (coefficients m 0 k 0)*(coefficients m 0 p 0)+
    ∑ i : Fin 3,(coefficients m 0 k i.succ)*(coefficients m 0 p i.succ)=_
  simp only [coefficients,PiLp.toLp_apply,Fin.cons_zero,Fin.cons_succ,diag,
    attenuation,zero_mul,neg_zero,Real.exp_zero,one_mul]
  simp only [div_eq_mul_inv,mul_inv]
  rw [Finset.sum_congr rfl (fun i _ => show k i*(energy m k)⁻¹*(p i*(energy m p)⁻¹) =
    (k i*p i)*((energy m k)⁻¹*(energy m p)⁻¹) by ring),←Finset.sum_mul]
  change _=(m^2+∑ i,k i*p i)*_
  ring

private theorem band_projector {m : ℝ} (hm : 0<m) (p : Spatial) :
    let P := seaEnergyBand true m p
    P*P=P ∧ Pᴴ=P := by
  let N := projector (coefficients m 0 p)
  have sq : N*N=N := projector_idempotent _ (coefficients_norm_sq hm (by norm_num) p)
  change (1-N)*(1-N)=1-N ∧ (1-N)ᴴ=1-N
  constructor
  · simp only [sub_mul,mul_sub,one_mul,mul_one,sq,sub_self,sub_zero]
  · rw [conjTranspose_sub,conjTranspose_one,show Nᴴ=N from projector_adjoint _]

/-- The negative intermediate band compressed to the original positive spin
space, computed with the concrete four Dirac matrices. -/
theorem negative_sandwich {m : ℝ} (hm : 0<m) (p k : Spatial) :
    let P := seaEnergyBand true m p
    P*seaEnergyBand false m k*P =
      (((1-(m^2+⟪p,k⟫)/(energy m p*energy m k))/2:ℝ):ℂ) • P := by
  intro P
  let A := diracSlash (coefficients m 0 p)
  let B := diracSlash (coefficients m 0 k)
  let z : ℂ := ((m^2+⟪p,k⟫)/(energy m p*energy m k):ℝ)
  have sq : A*A=1 := by simp [A,diracSlash_sq,coefficients_norm_sq hm (le_refl (0:ℝ))]
  have anti : A*B+B*A=(2*z) • (1:DiracMatrix) := by
    simpa only [A,B,free_coeff_inner hm,Complex.ofReal_mul,Complex.ofReal_ofNat,z] using
      wilson_slash_anticommutator (coefficients m 0 p) (coefficients m 0 k)
  have form : P=(1/2:ℂ) • (1+A) := by change 1-(1/2:ℂ) • (1-A)=_; module
  have PA : P*A=P := by rw [form,smul_mul_assoc,add_mul,one_mul,sq,add_comm]
  have AP : A*P=P := by rw [form,mul_smul_comm,mul_add,mul_one,sq,add_comm]
  have pp : P*P=P := (band_projector hm p).1
  have twice : P*B*P+P*B*P=(2*z) • P := by
    calc _ = (P*A)*B*P+P*B*(A*P) := by rw [PA,AP]
         _ = P*(A*B+B*A)*P := by noncomm_ring
         _ = _ := by rw [anti,mul_smul_comm,mul_one,smul_mul_assoc,pp]
  change P*((1/2:ℂ) • (1-B))*P=(((1-(m^2+⟪p,k⟫)/(energy m p*energy m k))/2:ℝ):ℂ) • P
  rw [Complex.ofReal_div,Complex.ofReal_sub]
  change _=((1-z)/2) • P
  rw [mul_smul_comm,mul_sub,mul_one,smul_mul_assoc,sub_mul,pp]
  linear_combination (norm := module) (-1/4:ℂ) • twice

/-- The four band blocks, with the real pair amplitude only on the two
off-diagonal transitions. P is the incoming and Q the outgoing positive band. -/
def transfer (a : ℝ) (P Q : DiracMatrix) : DiracMatrix :=
  Q*P+(1-Q)*(1-P)+(a:ℂ) • ((1-Q)*P+Q*(1-P))

theorem transfer_adjoint (a : ℝ) {P Q : DiracMatrix} (hp : Pᴴ=P) (hq : Qᴴ=Q) :
    (transfer a P Q)ᴴ=transfer a Q P := by
  simp only [transfer,conjTranspose_add,conjTranspose_smul,conjTranspose_mul,
    conjTranspose_sub,conjTranspose_one,hp,hq,Complex.star_def,Complex.conj_ofReal]
  rw [add_comm (P*(1-Q))]

private theorem two_step (a : ℝ) {P Q : DiracMatrix} (hp : P*P=P) (hq : Q*Q=Q) :
    P*(transfer a Q P*transfer a P Q)*P =
      P-(1-(a:ℂ)^2) • (P*(1-Q)*P) := by
  let N := 1-Q
  let E := Q+(a:ℂ) • N
  have np : (1-P)*P=0 := by rw [sub_mul,one_mul,hp,sub_self]
  have pn : P*(1-P)=0 := by rw [mul_sub,mul_one,hp,sub_self]
  have right : transfer a P Q*P=E*P := by
    simp only [transfer,add_mul,smul_mul_assoc,mul_assoc,hp,np,mul_zero,add_zero,E,N]
  have left : P*transfer a Q P=P*E := by
    simp only [transfer,mul_add,mul_smul_comm,←mul_assoc,hp,pn,zero_mul,zero_add,add_zero,E,N]
  have nq : N*Q=0 := by change (1-Q)*Q=0; rw [sub_mul,one_mul,hq,sub_self]
  have qn : Q*N=0 := by change Q*(1-Q)=0; rw [mul_sub,mul_one,hq,sub_self]
  have nn : N*N=N := by change N*(1-Q)=N; rw [mul_sub,mul_one,nq,sub_zero]
  have ee : E*E=Q+(a:ℂ)^2 • N := by
    simp only [E,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,hq,nq,qn,nn,
      smul_zero,zero_add,add_zero,smul_smul,pow_two]
  calc P*(transfer a Q P*transfer a P Q)*P = (P*transfer a Q P)*(transfer a P Q*P) := by noncomm_ring
       _ = P*(E*E)*P := by rw [left,right]; noncomm_ring
       _ = _ := by
         rw [ee,mul_add,mul_smul_comm,add_mul,smul_mul_assoc]
         dsimp only [N]; simp only [mul_sub,mul_one,sub_mul,hp]; module

def pairMass (m : ℝ) (k p : Spatial) := (energy m k+energy m p)^2-‖k-p‖^2
def pairAmplitude (L m : ℝ) (k p : Spatial) := lightMark L m (-pairMass m k p)
def loss (L m : ℝ) (k p : Spatial) := ((1-pairAmplitude L m k p^2)/2)*
  (1-(m^2+⟪k,p⟫)/(energy m k*energy m p))

def densitySlot (L m : ℝ) (k p : Spatial) :=
  transfer (pairAmplitude L m k p) (seaEnergyBand true m p) (seaEnergyBand true m k)

/-- At zero spatial transfer the full four-band density is the unit charge. -/
theorem zero_transfer {m : ℝ} (hm : 0<m) (L : ℝ) (p : Spatial) :
    densitySlot L m p p=1 := by
  let P := seaEnergyBand true m p
  have idempotent : P*P=P := (band_projector hm p).1
  change P*P+(1-P)*(1-P)+_ • ((1-P)*P+P*(1-P))=1
  simp only [mul_sub,sub_mul,one_mul,mul_one,idempotent,sub_self,add_zero,smul_zero,sub_zero]
  abel

theorem slot_adjoint {m : ℝ} (hm : 0<m) (L : ℝ) (k p : Spatial) :
    (densitySlot L m k p)ᴴ=densitySlot L m p k := by
  rw [densitySlot,transfer_adjoint _ (band_projector hm p).2 (band_projector hm k).2]
  simp only [densitySlot,pairAmplitude,pairMass,norm_sub_rev k p,add_comm (energy m k)]

theorem compressed_return {m : ℝ} (hm : 0<m) (L : ℝ) (p k : Spatial) :
    let P := seaEnergyBand true m p
    P*(densitySlot L m p k*densitySlot L m k p)*P = ((1-loss L m k p:ℝ):ℂ) • P := by
  intro P
  have symm : pairAmplitude L m p k=pairAmplitude L m k p := by
    simp only [pairAmplitude,pairMass,norm_sub_rev p k,add_comm (energy m p)]
  unfold densitySlot
  rw [symm,two_step _ (band_projector hm p).1 (band_projector hm k).1]
  have complement : 1-seaEnergyBand true m k=seaEnergyBand false m k := by simp [seaEnergyBand]
  rw [complement,negative_sandwich hm p k,smul_smul]
  simp only [loss,real_inner_comm k p,mul_comm (energy m k) (energy m p)]
  push_cast; module

/-- The commutator of opposite translations returns to the same incoming
momentum. The two intermediate spatial momenta are p+k and p−k. -/
theorem charged_algebra {m : ℝ} (hm : 0<m) (L : ℝ) (p k : Spatial) :
    let P := seaEnergyBand true m p
    P*(densitySlot L m p (p+k)*densitySlot L m (p+k) p -
       densitySlot L m p (p-k)*densitySlot L m (p-k) p)*P =
      ((loss L m (p-k) p-loss L m (p+k) p:ℝ):ℂ) • P := by
  intro P
  rw [mul_sub,sub_mul,compressed_return hm,compressed_return hm]
  push_cast; module

end UV.DiracTransfer
