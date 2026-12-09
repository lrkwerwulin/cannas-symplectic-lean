import CannasHarness.CodexAIGCChapter24NativeRefinementFormPullback

/-! The global reduced two-form represented by a compatible family
on the certified regular disk atlas of the literal orbit quotient.
This is an atlas-level differential-form model, not an added
intrinsic orbifold exterior-algebra API. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Topology ChartedSpace
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Smooth.Ch24FiniteStabilizer

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G] [CompactSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  {ψ : SmoothAction D G E M} {η : SymplecticForm E M} {μ : M → D →L[ℝ] ℝ}
  {hμ : IsMomentMap ψ η μ} {ξ : D →L[ℝ] ℝ} {hreg : NativeRegularMomentValue E μ ξ}

local notation "Chart" => NativeRegularDiskChart hμ ξ hreg

/-- The actual chart model, without making independent coordinate
choices at different points of one disk. -/
abbrev NativeRegularDiskChart.modelSpace (c : Chart) :=
  momentCutKernel μ c.base.val c.P

local notation:max "K[" c "]" => NativeRegularDiskChart.modelSpace c

/-- Actual alternating two-form coefficients on an open disk,
stored only on the disk (not on an arbitrary extension to the model). -/
abbrev NativeRegularDiskChart.TwoCoefficients (c : Chart) :=
  c.model.disk → K[c] [⋀^Fin 2]→L[ℝ] ℝ

/-- A zero extension to the whole vector model, so the pinned
Mathlib derivative can be used. On the open disk its germ is
independent of all off-disk values. -/
def NativeRegularDiskChart.extendTwoCoefficients (c : Chart) (b : c.TwoCoefficients) :
    K[c] → K[c] [⋀^Fin 2]→L[ℝ] ℝ := by
  classical
  exact fun u ↦ if hu : u ∈ c.model.disk then b ⟨u,hu⟩ else 0

@[simp] theorem NativeRegularDiskChart.extendTwoCoefficients_apply (c : Chart)
    (b : c.TwoCoefficients) (u : K[c]) (hu : u ∈ c.model.disk) :
    c.extendTwoCoefficients b u = b ⟨u,hu⟩ := by
  simp only [NativeRegularDiskChart.extendTwoCoefficients,dif_pos hu]

/-- The exact original pullback viewed as a coefficient field
on the actual disk, with no extension encoded in its data. -/
abbrev NativeRegularDiskChart.inducedTwoCoefficients (c : Chart) : c.TwoCoefficients :=
  fun u ↦ c.model.restrictedForm η u.val

/-- On the disk, the extension agrees as a germ with the original
full-domain pullback, so it computes the same exterior derivative. -/
theorem NativeRegularDiskChart.extend_induced_eventuallyEq (c : Chart)
    (u : K[c]) (hu : u ∈ c.model.disk) :
    c.extendTwoCoefficients c.inducedTwoCoefficients =ᶠ[𝓝 u]
      (c.model.restrictedForm η : K[c] → K[c] [⋀^Fin 2]→L[ℝ] ℝ) := by
  filter_upwards [c.model.disk_open.mem_nhds hu] with v hv
  exact c.extendTwoCoefficients_apply c.inducedTwoCoefficients v hv

/-- Pullback of coefficients uses only the target form at the actual
image point. In particular zero extensions do not affect the
transition pullback at points mapped into the target disk. -/
theorem nativeModelForm_pullback_congr_value
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f : A → B) (b d : B → B [⋀^Fin 2]→L[ℝ] ℝ) (u : A) (h : b (f u) = d (f u)) :
    Form.pullback (E := A) f (b : Form B B 2) u =
      Form.pullback (E := A) f (d : Form B B 2) u := by
  let df : A →L[ℝ] B := mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) f u
  change (b (f u)).compContinuousLinearMap df = (d (f u)).compContinuousLinearMap df
  rw [h]

/-- A symplectic two-form in the explicit atlas-family model of this
regular quotient: its disk coefficients are smooth, closed,
nondegenerate, stabilizer invariant, and agree under *every* smooth
local model map that represents the same actual orbit. The last
condition in particular includes all genuine common refinements.
The type does not posit an intrinsic orbifold tangent bundle. -/
structure NativeRegularAtlasSymplecticFamily (hμ : IsMomentMap ψ η μ) (ξ : D →L[ℝ] ℝ)
    (hreg : NativeRegularMomentValue E μ ξ) where
  coefficients : ∀ c : NativeRegularDiskChart hμ ξ hreg, c.TwoCoefficients
  smooth : ∀ c : NativeRegularDiskChart hμ ξ hreg, ContDiffOn ℝ ∞ (c.extendTwoCoefficients (coefficients c)) c.model.disk
  closed : ∀ (c : NativeRegularDiskChart hμ ξ hreg) (u : K[c]), u ∈ c.model.disk →
    extDerivWithin (c.extendTwoCoefficients (coefficients c)) c.model.disk u = 0
  nondegenerate : ∀ (c : NativeRegularDiskChart hμ ξ hreg) (u : c.model.disk) (v : K[c]),
    (∀ w : K[c], coefficients c u ![v,w] = 0) → v = 0
  invariant : ∀ (c : NativeRegularDiskChart hμ ξ hreg) (h : ψ.stabilizer c.base.val) (u : c.model.disk),
    Form.pullback (E := K[c]) (c.model.linear h)
      (c.extendTwoCoefficients (coefficients c) : Form K[c] K[c] 2) u.val = coefficients c u
  compatible : ∀ (c d : NativeRegularDiskChart hμ ξ hreg) (f : K[c] → K[d]) (U : Set K[c]),
    IsOpen U → U ⊆ c.model.disk → ContDiffOn ℝ ∞ f U → MapsTo f U d.model.disk →
    (∀ v ∈ U, ∃ g : G, ψ.action g (c.model.param v) = d.model.param (f v)) →
    ∀ (u : K[c]) (_ : u ∈ U),
      Form.pullback (E := K[c]) f (d.extendTwoCoefficients (coefficients d) : Form K[d] K[d] 2) u =
        c.extendTwoCoefficients (coefficients c) u

/-- Extensionality is on genuine disk values; changes to any irrelevant
off-disk model values are not changes to the family. -/
@[ext] theorem NativeRegularAtlasSymplecticFamily.ext_disk
    {a b : NativeRegularAtlasSymplecticFamily hμ ξ hreg}
    (h : ∀ (c : Chart) (u : c.model.disk), a.coefficients c u = b.coefficients c u) : a = b := by
  have he : a.coefficients = b.coefficients := funext fun c ↦ funext (h c)
  cases a
  cases b
  cases he
  rfl

/-- The descended atlas-family form from the actual ambient closed
symplectic form. Every coefficient is the genuine slice pullback,
and all gluing laws are proved rather than carried as assumptions. -/
def nativeRegularAtlasReducedForm (hμ : IsMomentMap ψ η μ) (ξ : D →L[ℝ] ℝ)
    (hreg : NativeRegularMomentValue E μ ξ) (hα : ψ.IsSymplectic η) :
    NativeRegularAtlasSymplecticFamily hμ ξ hreg where
  coefficients := fun c ↦ c.inducedTwoCoefficients
  smooth := by
    intro c u hu
    have h := (c.local_reduced_form hα).1 u hu
    exact ((h.contDiffAt (c.model.disk_open.mem_nhds hu)).congr_of_eventuallyEq
      (c.extend_induced_eventuallyEq u hu)).contDiffWithinAt
  closed := by
    intro c u hu
    rw [(c.extend_induced_eventuallyEq u hu).extDerivWithin_eq_nhds]
    exact (c.local_reduced_form hα).2.1 u hu
  nondegenerate := by
    intro c u v hv
    exact (c.local_reduced_form hα).2.2.1 u.val u.property v hv
  invariant := by
    intro c h u
    have hi := c.model.invariant h u.property
    have he := nativeModelForm_pullback_congr_value (c.model.linear h)
      (c.extendTwoCoefficients c.inducedTwoCoefficients) (c.model.restrictedForm η) u.val
      (c.extendTwoCoefficients_apply c.inducedTwoCoefficients _ hi)
    exact he.trans ((c.local_reduced_form hα).2.2.2 h u.val u.property)
  compatible := by
    intro c d f U hU hSub hf hfT hMove u hu
    letI : Finite ↥(ψ.stabilizer d.base.val) :=
      stabilizer_finite_of_moment_regular ψ η μ hμ d.base.val (hreg d.base)
    have h := NativeSmoothOverlapDisk.restrictedForm_pullback_of_orbit_preserving
      (S₀ := c.model) (S₁ := d.model) hμ hα f U hU hSub hf hfT hMove hu
    have he := nativeModelForm_pullback_congr_value f
      (d.extendTwoCoefficients d.inducedTwoCoefficients) (d.model.restrictedForm η) u
      (d.extendTwoCoefficients_apply d.inducedTwoCoefficients _ (hfT hu))
    exact he.trans (h.trans (c.extendTwoCoefficients_apply c.inducedTwoCoefficients u (hSub hu)).symm)

end CannasHarness.Smooth.Ch24FiniteSlice
