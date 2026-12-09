import CannasHarness.CodexAIGCUnnumbered29PhaseContinuity
import CannasHarness.CodexAIGCUnnumbered29SliceSmooth

/-!
# The actual open quotient vertex chart

The complement-nonzero orbit subspace of the Delzant level is
homeomorphic to the strict-slack open retained coordinate domain.
The inverse is the explicit positive-real fill followed by the actual
orbit projection.
-/
set_option autoImplicit false
noncomputable section

namespace CannasHarness.Delzant
open Set Topology
open scoped ContDiff
variable {n d : ℕ}

variable (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) (face : Fin n ↪ Fin d)

/-- The open vertex phase patch in the actual orbit quotient. -/
def ch29VertexQuotientPatch : Set (ch29KernelOrbitQuotient v bounds) :=
  Quotient.mk (ch29KernelOrbitSetoid v bounds) '' ch29NonzeroPhasePatch v bounds face

theorem ch29VertexQuotientPatch_isOpen : IsOpen (ch29VertexQuotientPatch v bounds face) :=
  (ch29NonzeroPhasePatch_quotientTopology v bounds face).2.1

variable (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (hb : ∀ i, v (face i) = b i)
local notation "U₀" => ch29NonzeroPhasePatch v bounds face
local notation "Q₀" => ch29VertexQuotientPatch v bounds face
local notation "W₀" => ch29SliceCoordinateDomain v bounds face b hb
local notation "q₀" => Quotient.mk (ch29KernelOrbitSetoid v bounds)

/-- The actual filled point, mapped to its orbit in the open patch. -/
def ch29VertexChartFillClass (w : W₀) : Q₀ := by
  have hp := ch29FillSlice_positiveLevel v bounds face b hb w.1 w.2
  let z : zeroLevel v bounds := ⟨ch29FillSlice v bounds face b hb w.1, hp.1⟩
  have hzU : z ∈ U₀ := by
    intro j hj
    obtain ⟨r, hr, he⟩ := hp.2 j hj
    change ch29FillSlice v bounds face b hb w.1 j ≠ 0
    rw [he]
    exact Complex.ofReal_ne_zero.mpr hr.ne'
  exact ⟨q₀ z, ⟨z,hzU,rfl⟩⟩

private theorem fillClass_coe (w : W₀) :
    (ch29VertexChartFillClass v bounds face b hb w).1 =
      q₀ ⟨ch29FillSlice v bounds face b hb w.1,
        (ch29FillSlice_positiveLevel v bounds face b hb w.1 w.2).1⟩ := rfl

/-- Normalize a genuine level point in the phase patch, then retain just
its selected complex coordinates. -/
def ch29VertexChartRetain (z : U₀) : W₀ := by
  let y := ch29NormalizePhase v bounds face b hb z
  exact ⟨y.1 ∘ face, (ch29FillSlice_reconstruct v bounds face b hb y.1 y.2
    (ch29NormalizePhase_positive v bounds face b hb z)).1⟩

theorem ch29VertexChartRetain_continuous :
    Continuous (ch29VertexChartRetain v bounds face b hb) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact (continuous_apply (face i)).comp
    (continuous_subtype_val.comp (ch29NormalizePhase_continuous v bounds face b hb))

private theorem fillClass_retain (z : U₀) :
    (ch29VertexChartFillClass v bounds face b hb
      (ch29VertexChartRetain v bounds face b hb z)).1 = q₀ z.1 := by
  let y := ch29NormalizePhase v bounds face b hb z
  have he : ch29FillSlice v bounds face b hb (y.1 ∘ face) = y.1 :=
    (ch29FillSlice_reconstruct v bounds face b hb y.1 y.2
      (ch29NormalizePhase_positive v bounds face b hb z)).2
  rw [fillClass_coe]
  let w := ch29VertexChartRetain v bounds face b hb z
  have hy : (⟨ch29FillSlice v bounds face b hb w.1,
      (ch29FillSlice_positiveLevel v bounds face b hb w.1 w.2).1⟩ : zeroLevel v bounds) = y :=
    Subtype.ext he
  rw [hy]
  exact (Quotient.sound (ch29NormalizePhase_sameOrbit v bounds face b hb z)).symm

private theorem fillClass_bijective :
    Function.Bijective (ch29VertexChartFillClass v bounds face b hb) := by
  constructor
  · intro w w' he
    let z : zeroLevel v bounds := ⟨ch29FillSlice v bounds face b hb w.1,
      (ch29FillSlice_positiveLevel v bounds face b hb w.1 w.2).1⟩
    let z' : zeroLevel v bounds := ⟨ch29FillSlice v bounds face b hb w'.1,
      (ch29FillSlice_positiveLevel v bounds face b hb w'.1 w'.2).1⟩
    have hor : (ch29KernelOrbitSetoid v bounds).r z z' :=
      Quotient.exact (congrArg Subtype.val he)
    have hpos := (ch29FillSlice_positiveLevel v bounds face b hb w.1 w.2).2
    have hpos' := (ch29FillSlice_positiveLevel v bounds face b hb w'.1 w'.2).2
    have hn : ∀ j ∉ range face, z.1 j ≠ 0 := by
      intro j hj
      obtain ⟨r, hr, h⟩ := hpos j hj
      change ch29FillSlice v bounds face b hb w.1 j ≠ 0
      rw [h]
      exact Complex.ofReal_ne_zero.mpr hr.ne'
    obtain ⟨y, _, hu⟩ := ch29Kernel_existsUnique_positiveRealRepresentative v bounds face b hb z hn
    have hz : z = y := hu z ⟨(ch29KernelOrbitSetoid v bounds).refl z, hpos⟩
    have hz' : z' = y := hu z' ⟨hor, hpos'⟩
    apply Subtype.ext
    funext i
    have H := congrArg (fun x : zeroLevel v bounds ↦ x.1 (face i)) (hz.trans hz'.symm)
    change ch29FillSlice v bounds face b hb w.1 (face i) =
      ch29FillSlice v bounds face b hb w'.1 (face i) at H
    simpa only [ch29FillSlice_retained] using H
  · intro u
    obtain ⟨z, hz, he⟩ := u.2
    refine ⟨ch29VertexChartRetain v bounds face b hb ⟨z,hz⟩, Subtype.ext ?_⟩
    exact (fillClass_retain v bounds face b hb ⟨z,hz⟩).trans he

private theorem fillClass_continuous : Continuous (ch29VertexChartFillClass v bounds face b hb) := by
  apply Continuous.subtype_mk
  have h : Continuous (fun w : W₀ ↦ ch29FillSlice v bounds face b hb w.1) :=
    continuousOn_iff_continuous_restrict.mp
      (ch29FillSlice_smoothOn_and_pullback v bounds face b hb).1.continuousOn
  exact continuous_quotient_mk'.comp (h.subtype_mk _)

/-- Actual vertex chart: the open kernel-orbit subspace is homeomorphic
to the strict-slack domain in the retained complex vector space.
Its inverse is the genuine positive-real fill followed by the orbit map. -/
def ch29VertexQuotientHomeomorph : Q₀ ≃ₜ W₀ := by
  let e := Equiv.ofBijective (ch29VertexChartFillClass v bounds face b hb)
    (fillClass_bijective v bounds face b hb)
  let qR := (Q₀).restrictPreimage q₀
  have htop := ch29NonzeroPhasePatch_quotientTopology v bounds face
  have hqR : IsQuotientMap qR := htop.2.2
  let toU : (q₀ ⁻¹' Q₀ : Set (zeroLevel v bounds)) → U₀ :=
    fun z ↦ ⟨z.1, htop.1 ▸ z.2⟩
  have htoU : Continuous toU := continuous_subtype_val.subtype_mk _
  have hcomp : e.symm ∘ qR = (ch29VertexChartRetain v bounds face b hb) ∘ toU := by
    funext z
    apply e.injective
    change e (e.symm (qR z)) = e (ch29VertexChartRetain v bounds face b hb (toU z))
    rw [e.apply_symm_apply]
    apply Subtype.ext
    exact (fillClass_retain v bounds face b hb (toU z)).symm
  have hci : Continuous e.symm := hqR.continuous_iff.mpr (by
    rw [hcomp]
    exact (ch29VertexChartRetain_continuous v bounds face b hb).comp htoU)
  exact (show W₀ ≃ₜ Q₀ from
    { e with
      continuous_toFun := fillClass_continuous v bounds face b hb
      continuous_invFun := hci }).symm

theorem ch29VertexQuotientHomeomorph_symm_apply (w : W₀) :
    (ch29VertexQuotientHomeomorph v bounds face b hb).symm w =
      ch29VertexChartFillClass v bounds face b hb w := rfl

/-- The actual chart coordinates of a representative are its continuously
normalized and retained coordinates. -/
theorem ch29VertexQuotientHomeomorph_apply_class (z : U₀) :
    ch29VertexQuotientHomeomorph v bounds face b hb ⟨q₀ z.1, ⟨z.1,z.2,rfl⟩⟩ =
      ch29VertexChartRetain v bounds face b hb z := by
  let e := ch29VertexQuotientHomeomorph v bounds face b hb
  apply e.symm.injective
  change e.symm (e _) = _
  rw [e.symm_apply_apply]
  apply Subtype.ext
  exact (fillClass_retain v bounds face b hb z).symm

#print axioms ch29VertexQuotientPatch_isOpen
#print axioms ch29VertexQuotientHomeomorph
#print axioms ch29VertexQuotientHomeomorph_symm_apply
#print axioms ch29VertexQuotientHomeomorph_apply_class

end CannasHarness.Delzant
