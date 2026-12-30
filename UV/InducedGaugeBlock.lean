import UV.InducedGaugeVariation
import UV.InducedVertexSymbol

/-! Identification of the longitudinal mark with the commutator of
the infinitesimal charged-coordinate change and the free symbol. -/
noncomputable section
open Matrix Real
namespace UV.SoftMass.Vertex
open Torus

def xi (q u : DiracMomentum) : ℂ := -Complex.I * coeff q u
def generator (e : ℝ) (q u : DiracMomentum) : DiracMatrix :=
  (-Complex.I*e) • (xi q u • (1:DiracMatrix))

theorem potential (q u : DiracMomentum) (b : Fin 4) :
    Complex.I * (q b:ℂ) * xi q u = (along q u b:ℂ) := by
  simp only [along,xi,PiLp.smul_apply,smul_eq_mul,Complex.ofReal_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem longitudinal (m e : ℝ) (q k u : DiracMomentum) :
    generator e q u * freeDiracSymbol m k - freeDiracSymbol m (k+q) * generator e q u =
    (Complex.I*e) • diracSlash (along q u) := by
  unfold generator
  rw [smul_mul_assoc,smul_mul_assoc,one_mul,mul_smul_comm,mul_smul_comm,mul_one,
    ←smul_sub,←smul_sub,freeDiracSymbol,freeDiracSymbol,diracSlash_add,smul_add]
  rw [show Complex.I • diracSlash k+(m:ℂ) • (1:DiracMatrix) -
    (Complex.I • diracSlash k+Complex.I • diracSlash q+(m:ℂ) • 1) =
    (-Complex.I) • diracSlash q by rw [neg_smul];abel]
  simp only [along,xi,diracSlash_real_smul,smul_smul]
  congr 1
  ring_nf
  rw [show Complex.I^3=Complex.I^2*Complex.I by ring,Complex.I_sq]
  ring

theorem project_block (L m e : ℝ) (l k u : DiracMomentum) :
    generator e (l-k) u * freeDiracSymbol m k - freeDiracSymbol m l * generator e (l-k) u +
      (Complex.I*e) • ((exp (-L*(‖l‖+‖k‖)):ℂ) • diracSlash (across (l-k) u)) =
    (Complex.I*e) • symbol L k (l-k) u := by
  have h := longitudinal m e (l-k) k u
  rw [add_sub_cancel] at h
  rw [h,←smul_add,symbol,current,diracSlash_add,diracSlash_real_smul,attenuation,add_sub_cancel]

variable {K : Type} [Fintype K] [DecidableEq K]
theorem pack_mul_local (M : K → K → DiracMatrix) (D : K → DiracMatrix) :
    pack M * localSpin D = pack (fun a b => M a b * D b) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [localSpin,pack,mul_apply,of_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · simp
  · intro k _ h
    simp [h]
  simp

end UV.SoftMass.Vertex
