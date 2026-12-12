import UV.WilsonSmoothAssembly

/-! Photon contraction of each actual marked charged path. A vertex
with q marks receives exactly q distinct labels. Pairings include
internal, mixed and external contractions on the same two-copy law. -/
noncomputable section
namespace UV.WilsonCharge.Bare
open Classical Finset MeasureTheory Filter UV.ExtendCurvaturePotential UV.FurtherCurvatureShell

abbrev Law.ρ (L : Law) := (normalizedReturn L.d).prod L.η
instance (L : Law) : IsProbabilityMeasure L.ρ := by
  letI := normalized_return_probability L.hd
  unfold Law.ρ
  infer_instance

abbrev Boundary (b : ℕ) := Fin b → FourierBoundaryPort
abbrev Joint := PreparedSample × PhotonSample
variable {b : ℕ} (t : Boundary b) (L : Law)
def test (a : Joint) := testedBoundaryWord t a.1.1 (a.1.2,a.2)

theorem test_two : MemLp (test t) 2 (L.μ.prod L.ν) :=
  (boundary_word_moments L.field L.ρ (fun i => modeEnergy (t i).1)
    (fun i => mode_energy_pos (t i).1.property)
    (fun i => boundaryFourierTest (t i).1 (t i).2.1 (t i).2.2)).1

namespace Row

abbrev Marks (r : Row) := (v : r.V) × Fin (r.vertex v).order
abbrev degree (r : Row) := Fintype.card r.Marks
def owner (r : Row) (i : Fin r.degree) := ((Fintype.equivFin r.Marks).symm i).1

theorem owner_count (r : Row) (v : r.V) :
    (univ.filter fun i => r.owner i=v).card=(r.vertex v).order := by
  rw [card_filter,←(Fintype.equivFin r.Marks).sum_comp]
  simp only [owner,Equiv.symm_apply_apply]
  rw [Fintype.sum_sigma]
  rw [sum_eq_single v]
  · simp
  · intro i _ hne; simp [hne]
  · simp

theorem owns_marks (r : Row) : Function.Surjective r.owner := by
  intro v
  obtain ⟨i,hi⟩ := card_pos.mp ((r.vertex v).pos.trans_eq (r.owner_count v).symm)
  exact ⟨i,(mem_filter.mp hi).2⟩

def axis (r : Row) (v : r.V) := (r.vertex v).axis
def dir (r : Row) (v : r.V) := (r.vertex v).dir
def k (r : Row) (v : r.V) := (r.vertex v).outMode
def l (r : Row) (v : r.V) := (r.vertex v).inMode

/-- The contraction uses a momentum sum for every positional Wick
matching. The boundary terms retain the actual quadrature coefficients. -/
def wick (r : Row) (g : WilsonGeometry) :=
  (r.weight g * markedHopPhase r.degree r.axis r.l (fun v => (r.vertex v).shift g)) *
    positionalBoundaryTransfers r.owner r.axis r.dir r.k r.l t g

def joint (r : Row) (g : WilsonGeometry) (z : PhotonSample × PhotonSample) :=
  r.weight g*(testedBoundaryWord t g z:ℂ) * ∏ i,(r.vertex i).read L.Z (g,z.1)

theorem pairing (r : Row) (hr : Bounded r.weight) :
    (∀ᵐ g ∂L.ρ,Integrable (joint t L r g) (L.ν.prod L.ν)) ∧
    Integrable (fun g => ∫ z,joint t L r g z ∂L.ν.prod L.ν) L.ρ ∧
    (∫ g,∫ z,joint t L r g z ∂L.ν.prod L.ν ∂L.ρ)=∫ g,wick t r g ∂L.ρ := by
  letI := normalized_return_probability L.hd
  obtain ⟨mr,C,cap⟩ := hr
  have z := prepared_boundary_hop_projection L.hd id measurable_id
    (measurePreserving_fst (μ:=normalizedReturn L.d) (ν:=L.η)) L.field L.hZ r.owner r.axis r.dir r.k r.l
    t r.weight mr cap
  simp only [id_eq,r.owner_count,positional_boundary_wick_transfers] at z
  exact z
end Row

def Poly.wick (p : Poly) := ∑ c,∫ g,Row.wick t (p.row c) g ∂L.ρ

theorem Poly.pairing (p : Poly) (hp : p.regular)
    (hi : Integrable (fun a : Joint => (test t a:ℂ)*p.read L.Z a.1) (L.μ.prod L.ν)) :
    (∫ a : Joint, (test t a:ℂ)*p.read L.Z a.1 ∂L.μ.prod L.ν) = Poly.wick t L p := by
  let e := (measurePreserving_prodAssoc L.ρ L.ν L.ν).symm
  let f := fun a : Joint => (test t a:ℂ)*p.read L.Z a.1
  have H := e.integrable_comp_of_integrable (g:=f) hi
  have eq (g : WilsonGeometry) (z : PhotonSample × PhotonSample) :
      f ((g,z.1),z.2)=∑ c,Row.joint t L (p.row c) g z := by
    simp only [f,test,Poly.read,Row.joint,Row.read,mul_sum]
    apply sum_congr rfl
    intro i _
    exact mul_left_comm _ _ _ |>.trans (mul_assoc _ _ _).symm
  have terms := fun c => Row.pairing t L (p.row c) (hp c)
  have inner : ∀ᵐ g ∂L.ρ, ∀ c,Integrable (Row.joint t L (p.row c) g) (L.ν.prod L.ν) :=
    ae_all_iff.mpr fun c => (terms c).1
  change (∫ a,f a ∂(L.ρ.prod L.ν).prod L.ν) = _
  rw [←e.integral_comp' f]
  exact (integral_prod _ H).trans (by
    calc
      _ = ∫ g,∑ c,∫ z,Row.joint t L (p.row c) g z ∂L.ν.prod L.ν ∂L.ρ := by
        apply integral_congr_ae
        filter_upwards [inner] with g hg
        exact (integral_congr_ae (.of_forall (eq g))).trans (integral_finset_sum _ (fun c _ => hg c))
      _ = _ := (integral_finset_sum _ (fun c _ => (terms c).2.1)).trans
        (sum_congr rfl fun c _ => (terms c).2.2))

end UV.WilsonCharge.Bare
