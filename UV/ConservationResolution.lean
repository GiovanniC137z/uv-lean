import UV.ContinuePhysicalPacketFibres

/-! Obtain the measurable outgoing momentum row from conservation itself. The sole conservation requirement is commutation with the spectral projections of total momentum. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped InnerProductSpace InnerProduct ENNReal Topology ComplexConjugate
namespace UV.SectorPlane
variable {E F K : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] [MeasurableSpace K] {μ : Measure K}



def restrictPacket (s : Set K) (hs : MeasurableSet s) (f : Lp F 2 μ) :=
  ((Lp.memLp f).indicator hs).toLp _

omit [CompleteSpace F] [InnerProductSpace ℂ F] in
theorem restrictPacket_ae (s : Set K) (hs : MeasurableSet s) (f : Lp F 2 μ) :
    (restrictPacket s hs f : K → F) =ᵐ[μ] s.indicator f := ((Lp.memLp f).indicator hs).coeFn_toLp

def Plane.Conserves (diamond : Plane E) (T : Plane E → Lp F 2 μ →L[ℂ] Lp F 2 μ) :=
  ∀ s : Set K, ∀ hs : MeasurableSet s, ∀ f,
    T diamond (restrictPacket s hs f)=restrictPacket s hs (T diamond f)

omit [CompleteSpace F] [InnerProductSpace ℂ F] in
theorem common_packet (s t : Set K) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (fs : μ s < ∞) (ft : μ t < ∞) (v : F) :
    restrictPacket t ht (indicatorConstLp 2 hs fs.ne v) =
      restrictPacket s hs (indicatorConstLp 2 ht ft.ne v) := by
  apply Lp.ext
  filter_upwards [restrictPacket_ae t ht (indicatorConstLp 2 hs fs.ne v),
    restrictPacket_ae s hs (indicatorConstLp 2 ht ft.ne v),
    indicatorConstLp_coeFn (p:=2) (hs:=hs) (hμs:=fs.ne) (c:=v),
    indicatorConstLp_coeFn (p:=2) (hs:=ht) (hμs:=ft.ne) (c:=v)] with x a b e g
  by_cases h : x ∈ s <;> by_cases k : x ∈ t <;> simp [a,b,h,k,e,g]

omit [CompleteSpace F] in
theorem Plane.Conserves.glue {diamond : Plane E} {T : Plane E → Lp F 2 μ →L[ℂ] Lp F 2 μ}
    (H : diamond.Conserves T) (s t : Set K) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (fs : μ s < ∞) (ft : μ t < ∞) (v : F) :
    t.indicator (T diamond (indicatorConstLp 2 hs fs.ne v)) =ᵐ[μ]
      s.indicator (T diamond (indicatorConstLp 2 ht ft.ne v)) := by
  have e := congrArg (T diamond) (common_packet s t hs ht fs ft v)
  rw [H,H] at e
  have h₀ := restrictPacket_ae t ht (T diamond (indicatorConstLp 2 hs fs.ne v))
  rw [e] at h₀
  exact h₀.symm.trans (restrictPacket_ae s hs _)

variable [SigmaFinite μ]
def Plane.totalRow (diamond : Plane E) (T : Plane E → Lp F 2 μ →L[ℂ] Lp F 2 μ)
    (v : F) (k : K) :=
  let j := spanningSetsIndex μ k
  T diamond (indicatorConstLp 2 (measurableSet_spanningSets μ j)
    (measure_spanningSets_lt_top μ j).ne v) k

omit [CompleteSpace F] in
theorem Plane.Conserves.row {diamond : Plane E} {T : Plane E → Lp F 2 μ →L[ℂ] Lp F 2 μ}
    (H : diamond.Conserves T) (v : F) :
    diamond.HasConservedPacketRow T v (diamond.totalRow T v) := by
  intro s hs fs
  have h (j : ℕ) := H.glue s (spanningSets μ j) hs (measurableSet_spanningSets μ j)
    fs (measure_spanningSets_lt_top μ j) v
  filter_upwards [ae_all_iff.2 h] with k hk
  specialize hk (spanningSetsIndex μ k)
  rw [indicator_of_mem (mem_spanningSetsIndex μ k)] at hk
  by_cases hks : k ∈ s
  · rw [indicator_of_mem hks] at hk ⊢
    exact hk
  rw [indicator_of_notMem hks] at hk ⊢
  exact hk

end UV.SectorPlane
