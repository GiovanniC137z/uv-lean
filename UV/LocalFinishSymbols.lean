import UV.LocalFinishAlgebra
/-! Algebraic identities on a common tested space for the opposite Pauli twists. -/
noncomputable section
namespace UV.LocalLaws
open Matrix
open scoped ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Op" => Matrix ι ι ℂ

theorem twist_square (K G : Op) (g : Gᴴ = G) (g2 : G * G = 1) (k : Kᴴ * G = G * K)
    (t : ℝ) :
    (K + (Complex.I*t) • G)ᴴ * (K + (Complex.I*t) • G) =
      Kᴴ * K + ((t:ℂ)^2) • (1 : Op) := by
  simp only [conjTranspose_add,conjTranspose_smul,map_mul,
    Complex.star_def,Complex.conj_ofReal,Complex.conj_I,g,add_mul,mul_add,
    smul_mul_assoc,mul_smul_comm,k,g2,smul_add,smul_neg,smul_smul,neg_mul,neg_smul]
  rw [show Complex.I*(t:ℂ)*(Complex.I*t)= -((t:ℂ)^2) by
    rw [mul_mul_mul_comm,Complex.I_mul_I]; ring,neg_smul]
  abel

private theorem twist_right (K G R A : Op) (g : Gᴴ = G) (g2 : G*G = 1)
    (k : Kᴴ * G = G * K) (t : ℝ)
    (r : R * (Kᴴ*K + ((t:ℂ)^2) • (1:Op)) = 1)
    (a : (K + (Complex.I*t) • G)*A = 1) :
    A = R * (Kᴴ - (Complex.I*t) • G) := by
  rw [←twist_square K G g g2 k t] at r
  have eq := congrArg (· * A) r
  dsimp only at eq
  rw [mul_assoc,mul_assoc,a,mul_one,one_mul] at eq
  simpa [conjTranspose_smul,Complex.star_def,g,neg_mul,neg_smul,sub_eq_add_neg] using eq.symm

theorem twist_mean (K G R A B : Op) (g : Gᴴ = G) (g2 : G*G = 1)
    (k : Kᴴ * G = G * K) (t : ℝ)
    (r : R * (Kᴴ*K + ((t:ℂ)^2) • (1:Op)) = 1)
    (a : (K + (Complex.I*t) • G)*A = 1)
    (b : (K - (Complex.I*t) • G)*B = 1) :
    R * Kᴴ = (1/2 : ℂ) • (A+B) ∧
    A - B = (-(2*Complex.I*t)) • (R * G) := by
  have hb := twist_right K G R B g g2 k (-t) (by simpa using r)
    (by simpa [sub_eq_add_neg] using b)
  simp only [Complex.ofReal_neg,mul_neg,neg_smul,sub_neg_eq_add] at hb
  rw [twist_right K G R A g g2 k t r a,hb,mul_sub,mul_add,mul_smul_comm]
  constructor <;> module

theorem twist_real (K G R A B : Op) (g : Gᴴ = G) (g2 : G*G = 1)
    (k : Kᴴ * G = G * K) {t : ℝ} (ht : 0<t)
    (r : R * (Kᴴ*K + ((t:ℂ)^2) • (1:Op)) = 1)
    (a : (K + (Complex.I*t) • G)*A = 1)
    (b : (K - (Complex.I*t) • G)*B = 1) :
    let T := (Complex.I/(2*t)) • (A*G)
    (1/2 : ℂ) • (T + Tᴴ) = (1/2 : ℂ) • R := by
  have h : (A * G)ᴴ = B * G := by
    have q := congrArg Matrix.conjTranspose a
    simp only [conjTranspose_mul,conjTranspose_one,conjTranspose_add,conjTranspose_smul,
      Complex.star_def,map_mul,Complex.conj_ofReal,Complex.conj_I,neg_mul,neg_smul,
      g] at q
    have p : G * Aᴴ * G * (K - (Complex.I*t) • G) = G * G := by
      have e : G * (K - (Complex.I*t) • G) = (Kᴴ + -((Complex.I*t) • G))*G := by
        rw [mul_sub,mul_smul_comm,add_mul,k,neg_mul,smul_mul_assoc,sub_eq_add_neg]
      rw [mul_assoc,e,←mul_assoc,mul_assoc G,q,mul_one]
    rw [conjTranspose_mul,g]
    have pb := congrArg (· * B) p
    dsimp only at pb
    rw [mul_assoc,b,mul_one,g2,one_mul] at pb
    rw [←pb,mul_assoc,g2,mul_one]
  dsimp
  rw [conjTranspose_smul,h]
  simp only [Complex.star_def,map_div₀,map_mul,Complex.conj_I,map_ofNat,
    Complex.conj_ofReal,neg_div,neg_smul]
  rw [←sub_eq_add_neg,←smul_sub,←sub_mul,(twist_mean K G R A B g g2 k t r a b).2,
    smul_mul_assoc,mul_assoc R,g2,mul_one,smul_smul (Complex.I/(2*(t:ℂ)))]
  rw [show Complex.I/(2*(t:ℂ)) * -(2*Complex.I*t) = 1 by
    have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp
    ring_nf
    simp [Complex.I_sq],one_smul]

theorem opposite_mass (D P N R : Op) (m M : ℂ) (hM : M ≠ 0)
    (hp : (D + M • (1:Op))*P = 1) (hn : (D - M • (1:Op))*N = 1)
    (hr : R * (M^2 • (1:Op) - D*D) = 1) :
    R * (m • (1:Op)-D) = ((1+m/M)/2) • P + ((1-m/M)/2) • N := by
  have a : (M^2 • (1:Op)-D*D)*P = M • (1:Op)-D := by
    rw [show M^2 • (1:Op)-D*D=(M • (1:Op)-D)*(D + M • (1:Op)) by
      simp only [sub_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_sub,smul_smul,pow_two]
      abel,mul_assoc,hp,mul_one]
  have b : (M^2 • (1:Op)-D*D)*N = -M • (1:Op)-D := by
    rw [show M^2 • (1:Op)-D*D=(-M • (1:Op)-D)*(D - M • (1:Op)) by
      simp only [neg_smul,sub_mul,mul_sub,neg_mul,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_sub,smul_neg,smul_smul,pow_two]
      abel,mul_assoc,hn,mul_one]
  have pa : P = R * (M • (1:Op)-D) := by rw [←a,←mul_assoc,hr,one_mul]
  have pb : N = R * (-M • (1:Op)-D) := by rw [←b,←mul_assoc,hr,one_mul]
  rw [pa,pb,←mul_smul_comm,←mul_smul_comm _ R,←mul_add]
  congr 1
  rw [smul_sub,smul_sub,smul_smul,smul_smul,sub_add_sub_comm,←add_smul,←add_smul]
  rw [show (1+m/M)/2*M+(1-m/M)/2*(-M)=m by field_simp; ring,
    show (1+m/M)/2+(1-m/M)/2=1 by ring,one_smul]

theorem rest_projector (G J Q : Op) (g2 : G*G=1) (gj : J*G= -(G*J)) (h s : ℂ)
    (hs : s^2=1) :
    let P := (1/2:ℂ) • ((1:Op)+s • G)
    let σ := (Complex.I/2) • (G*J-J*G)
    P * (Complex.I • J + (s*h) • σ) * Q = (1+h) • (P * (Complex.I • J) * Q) := by
  intro P σ
  have pg : P*G=s • P := by
    unfold P
    rw [smul_mul_assoc,add_mul,one_mul,smul_mul_assoc,g2,smul_comm s (1/2:ℂ),
      smul_add s,smul_smul s s,←pow_two,hs,one_smul,add_comm]
  have sp : P*σ = (s*Complex.I) • (P*J) := by
    unfold σ
    rw [gj,mul_smul_comm,sub_neg_eq_add,mul_add,←mul_assoc,pg,smul_mul_assoc]
    module
  rw [mul_add,mul_smul_comm,mul_smul_comm,sp,smul_smul,
    show s*h*(s*Complex.I)=h*Complex.I by rw [mul_mul_mul_comm,←pow_two,hs,one_mul]]
  simp only [add_mul,smul_mul_assoc]
  module

/-- Differentiate KG=1 in the two independent source directions and solve
the resulting mixed Leibniz equation before contracting exterior legs. -/
theorem double_amputation {A : Type*} [Ring A]
    (K G K₁ K₂ K₁₂ G₁ G₂ G₁₂ : A) (inv : G*K=1)
    (d1 : K*G₁+K₁*G=0) (d2 : K*G₂+K₂*G=0)
    (mixed : K*G₁₂+K₁*G₂+K₂*G₁+K₁₂*G=0) :
    G₁₂ = -(G*(K₁₂-K₁*G*K₂-K₂*G*K₁)*G) := by
  have t1 := congrArg (G*·) d1
  have t2 := congrArg (G*·) d2
  have t := congrArg (G*·) mixed
  simp only [mul_add,←mul_assoc,inv,one_mul,mul_zero] at t t1 t2
  rw [mul_assoc _ K₁ G₂,mul_assoc _ K₂ G₁,eq_neg_of_add_eq_zero_left t1,
    eq_neg_of_add_eq_zero_left t2] at t
  rw [eq_neg_iff_add_eq_zero]
  convert t using 1
  noncomm_ring

end UV.LocalLaws
