import UV.PauliFierzDomain

/-! A common photon cutoff on test vectors and an exponential majorant suffice for strong convergence, with no cutoff in the Hamiltonian. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

variable {N:ℕ} {a C:ℝ} {ι:Type} {l:Filter ι} [l.IsCountablyGenerated]
  {F:ι→Wave} {g:Wave}

theorem Major.diff {f g:Wave} (b:Major N a C f) (k:Major N a C g):
    Major N a (C+C) (f-g):=by
  refine ⟨add_nonneg b.nn k.nn,fun x h=>by simp [b.zero x h,k.zero x h],fun x=>?_⟩
  rw [Pi.sub_apply,add_mul]
  exact (norm_sub_le ..).trans (add_le_add (b.bd x) (k.bd x))

theorem ket_limit_zero (m:∀ᶠ i in l,Measurable (F i))
    (h:0<a) (q:∀ᶠ i in l,Major N a C (F i))
    (t:∀ z,Tendsto (fun i=>F i z) l (𝓝 0)):
    Tendsto (fun i=>∫ z,‖F i z‖^2 ∂fock) l (𝓝 0):=by
  have b:Tendsto (fun i=>∫ z,‖F i z‖^2 ∂fock) l (𝓝 (∫ _:Config,(0:ℝ) ∂fock)):=by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z=>C^2*roof N (a+a) z)
      (m.mono fun i mi=>(mi.norm.pow_const (2:ℕ)).aestronglyMeasurable)
      (q.mono fun i qi=>.of_forall fun z=>?_)
      ((roof_int N (add_pos h h)).1.const_mul _) (.of_forall fun z=>?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact qi.square z
    simpa using (t z).norm.pow 2
  simpa using b

theorem ket_limit (m:∀ i,Test (F i)) (b:Test g)
    (h:0<a) (q:∀ᶠ i in l,Major N a C (F i)) (c:Major N a C g)
    (t:∀ z,Tendsto (fun i=>F i z) l (𝓝 (g z))):
    Tendsto (fun i=>(m i).ket) l (𝓝 b.ket):=by
  have a':=ket_limit_zero (l:=l) (F:=fun i=>F i-g)
    (.of_forall fun i=>((m i).sub b).1) h (q.mono fun i hi=>hi.diff c)
    (fun z=>by simpa only [sub_self] using (t z).sub_const (g z))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have k (i):‖(m i).ket-b.ket‖^2=∫ z,‖(F i-g) z‖^2 ∂fock:=by
    rw [←Test.ket_sub];exact ((m i).sub b).square
  have p:=a'.sqrt
  simp_rw [←k,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] at p
  exact p

end UV.PauliFierz
