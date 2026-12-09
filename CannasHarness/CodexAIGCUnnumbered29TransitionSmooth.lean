import CannasHarness.CodexAIGCUnnumbered29PhaseSmooth
import CannasHarness.CodexAIGCUnnumbered29SliceSmooth
import CannasHarness.CodexAIGCUnnumbered29QuotientChart

/-! Smooth transitions for the actual quotient charts. -/
set_option autoImplicit false
noncomputable section
open Set Topology
open scoped ContDiff
namespace CannasHarness.Delzant
variable {n d : ℕ}

theorem ch29NormalizePhase_eq_explicit (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (face : Fin n ↪ Fin d) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i) (z : ch29NonzeroPhasePatch v bounds face) :
    (ch29NormalizePhase v bounds face b hb z).1 =
      diagonalAction (ch29ExplicitGauge v face b z.1.1) z.1.1 := by
  obtain ⟨a,⟨ha,haz⟩,hu⟩ := ch29Kernel_existsUnique_normalizes v face b hb z.1.1 z.2
  obtain ⟨c,hc,hcz⟩ := ch29NormalizePhase_sameOrbit v bounds face b hb z
  have hc' : c = a := hu c ⟨hc, fun j hj ↦ by
    rw [hcz]
    exact ch29NormalizePhase_apply_complement v bounds face b hb z ⟨j,hj⟩⟩
  have hg : ch29ExplicitGauge v face b z.1.1 = a :=
    hu _ (ch29ExplicitGauge_normalizes v face b hb z.1.1 z.2)
  rw [hg, ← hc', hcz]

variable (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (f g : Fin n ↪ Fin d) (b c : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (f i) = b i) (hc : ∀ i, v (g i) = c i)

/-- The intersection in the first coordinate patch. -/
def ch29TransitionDomain : Set (Fin n → ℂ) :=
  ch29SliceCoordinateDomain v bounds f b hb ∩
    ch29FillSlice v bounds f b hb ⁻¹' ch29OmittedNonzero g

/-- Fill in the first patch, normalize in the second, and retain the
second selected coordinates. -/
def ch29TransitionFormula (w : Fin n → ℂ) : Fin n → ℂ :=
  let z := ch29FillSlice v bounds f b hb w
  diagonalAction (ch29ExplicitGauge v g c z) z ∘ g

theorem ch29TransitionDomain_isOpen : IsOpen (ch29TransitionDomain v bounds f g b hb) := by
  exact ContinuousOn.isOpen_inter_preimage
    (ch29FillSlice_smoothOn_and_pullback v bounds f b hb).1.continuousOn
    (ch29SliceCoordinateDomain_isOpen v bounds f b hb) (ch29OmittedNonzero_isOpen g)

theorem ch29TransitionFormula_smoothOn :
    ContDiffOn ℝ ∞ (ch29TransitionFormula v bounds f g b c hb)
      (ch29TransitionDomain v bounds f g b hb) := by
  have hn : ContDiffOn ℝ ∞
      ((fun z ↦ diagonalAction (ch29ExplicitGauge v g c z) z) ∘ ch29FillSlice v bounds f b hb)
      (ch29TransitionDomain v bounds f g b hb) :=
    (ch29ExplicitNormalization_smooth v g c).comp
    ((ch29FillSlice_smoothOn_and_pullback v bounds f b hb).1.mono
      (fun _ h ↦ h.1)) (fun _ h ↦ h.2)
  apply contDiffOn_pi.mpr
  intro i
  exact contDiffOn_pi.mp hn (g i)

/-- On the overlap, the formula equals the second actual quotient chart
applied to the first chart's filled orbit. -/
theorem ch29TransitionFormula_eq_quotientChart (w : Fin n → ℂ)
    (hw : w ∈ ch29TransitionDomain v bounds f g b hb) :
    let z : zeroLevel v bounds := ⟨ch29FillSlice v bounds f b hb w,
      (ch29FillSlice_positiveLevel v bounds f b hb w hw.1).1⟩
    (ch29VertexQuotientHomeomorph v bounds g c hc
      ⟨Quotient.mk (ch29KernelOrbitSetoid v bounds) z, ⟨z,hw.2,rfl⟩⟩).1 =
      ch29TransitionFormula v bounds f g b c hb w := by
  dsimp only
  let z : zeroLevel v bounds := ⟨ch29FillSlice v bounds f b hb w,
    (ch29FillSlice_positiveLevel v bounds f b hb w hw.1).1⟩
  let u : ch29NonzeroPhasePatch v bounds g := ⟨z,hw.2⟩
  rw [ch29VertexQuotientHomeomorph_apply_class v bounds g c hc u]
  change (ch29NormalizePhase v bounds g c hc u).1 ∘ g = _
  rw [ch29NormalizePhase_eq_explicit]
  rfl

/-- The coordinate overlap is exactly the preimage of the second quotient
patch under the inverse of the first quotient chart. -/
theorem ch29TransitionDomain_iff_quotientPatch (w : ch29SliceCoordinateDomain v bounds f b hb) :
    w.1 ∈ ch29TransitionDomain v bounds f g b hb ↔
      ((ch29VertexQuotientHomeomorph v bounds f b hb).symm w).1 ∈
        ch29VertexQuotientPatch v bounds g := by
  rw [ch29VertexQuotientHomeomorph_symm_apply]
  let z : zeroLevel v bounds :=
    ⟨ch29FillSlice v bounds f b hb w.1, (ch29FillSlice_positiveLevel v bounds f b hb w.1 w.2).1⟩
  change (w.1 ∈ _ ∧ z.1 ∈ ch29OmittedNonzero g) ↔
    Quotient.mk (ch29KernelOrbitSetoid v bounds) z ∈ ch29VertexQuotientPatch v bounds g
  rw [show ch29VertexQuotientPatch v bounds g =
      Quotient.mk (ch29KernelOrbitSetoid v bounds) '' ch29NonzeroPhasePatch v bounds g from rfl]
  have he := (ch29NonzeroPhasePatch_quotientTopology v bounds g).1
  constructor
  · intro h
    exact ⟨z,h.2,rfl⟩
  · intro h
    have hh : z ∈ Quotient.mk (ch29KernelOrbitSetoid v bounds) ⁻¹'
        (Quotient.mk (ch29KernelOrbitSetoid v bounds) '' ch29NonzeroPhasePatch v bounds g) := h
    rw [he] at hh
    exact ⟨w.2, hh⟩

end CannasHarness.Delzant
#print axioms CannasHarness.Delzant.ch29NormalizePhase_eq_explicit
#print axioms CannasHarness.Delzant.ch29TransitionDomain_isOpen
#print axioms CannasHarness.Delzant.ch29TransitionFormula_smoothOn
#print axioms CannasHarness.Delzant.ch29TransitionFormula_eq_quotientChart

#print axioms CannasHarness.Delzant.ch29TransitionDomain_iff_quotientPatch
