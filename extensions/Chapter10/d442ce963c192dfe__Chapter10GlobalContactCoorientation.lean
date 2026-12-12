import CannasHarness.Chapter10ContactPositiveCone
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Exact global contact form iff coorientation of the quotient line

Cannas §10.1 print58/PDF66:b002. Proves the unchanged historical
statement on the original contact distribution. The local positive
covectors are glued inside the actual native cotangent bundle using
the proved smooth convex-section construction; no global form, metric,
partition, local frame, or trivialization is supplied as a premise.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch10GlobalContactCoorientation
open Ch10NativeCotangentFormBridge Ch10ContactPositiveCone
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SecondCountableTopology M]
local notation "IE" => 𝓘(ℝ,E)
local notation "ID" => 𝓘(ℝ,E →L[ℝ] ℝ)
local notation "IC" => 𝓘(ℝ,CotangentModel E)

/-- Construct a genuine global positive defining one-form from the
original quotient-line coorientation, including smoothness and exact
kernel. The contact condition is derived from the original distribution. -/
theorem exists_global_positive_defining_form (H : ContactStructure E M)
    (O : ContactCoorientation H) :
    ∃ α : Form E M 1, α.IsContactForm ∧ IsDefiningFormOn H.hyperplanes α univ ∧
      ∀ p : M, covectorOf α p ∈ positiveCone H O p := by
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (H := E) (M := M)
  letI : SigmaCompactSpace M := inferInstance
  obtain ⟨s,hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local IE
    (CotangentFiber E M) (positiveCone H O) (positiveCone_convex H O) (n := (⊤ : ℕ∞)) (by
      intro p
      obtain ⟨U,hU,hp,α,hα,hpos⟩ := O.locally_positive p
      refine ⟨U,hU.mem_nhds hp,covectorOf α,?_,?_⟩
      · change ContMDiffOn IE ((IE).prod ID) ∞ (sectionOf α) U
        exact sectionOf_contMDiffOn_of_isSmoothOn α hα.1 hU
      · intro q hq
        exact local_defining_mem_positiveCone H O U α hα hpos hq)
  let α : Form E M 1 := formOf s
  have hSection : ContMDiff IE IC ∞ (sectionOf α) := by
    change ContMDiff IE IC ∞ (sectionOf (formOf s))
    rw [sectionOf_formOf,modelWithCornersSelf_prod]
    exact s.contMDiff
  have hSmooth : α.IsSmooth := isSmooth_of_sectionOf_contMDiff α hSection
  have hCov (p : M) : covectorOf α p = s p := covectorOf_formOf s p
  have hDef : IsDefiningFormOn H.hyperplanes α univ := by
    refine ⟨?_,?_⟩
    · intro p
      simpa only [preimage_univ,inter_univ] using hSmooth p
    · intro p _
      obtain ⟨hne,hker⟩ := positiveCone_nonzero_kernel H O p (hs p)
      refine ⟨?_,?_⟩
      · apply (covectorOf_ne_zero_iff α p).mp
        rw [hCov]
        exact hne
      · intro v
        rw [← covectorOf_eval,hCov]
        exact hker v
  refine ⟨α,isContactForm_of_global_defining H α hDef,hDef,?_⟩
  intro p
  rw [hCov]
  exact hs p

/-- Exact unchanged original distribution-specific criterion.
The original quotient positive-ray model is retained; a global
contact form or a bundle-trivializing section is not assumed. -/
theorem global_contact_form_iff_coorientable (H : ContactStructure E M) :
    globalContactFormIffCoorientableStatement H := by
  constructor
  · rintro ⟨α,_,hα⟩
    exact ⟨coorientationOfGlobal H α hα⟩
  · rintro ⟨O⟩
    obtain ⟨α,hα,hDef,_⟩ := exists_global_positive_defining_form H O
    exact ⟨α,hα,hDef⟩

#print axioms exists_global_positive_defining_form
#print axioms global_contact_form_iff_coorientable
end CannasHarness.Smooth.Ch10GlobalContactCoorientation
