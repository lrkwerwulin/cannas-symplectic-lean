import CannasHarness.Chapter24ActualOpenInclusionDifferential

/-! The actual regular level in an open window, with its inherited
topology, canonical Euclidean slice atlas and original ambient kernel. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualOpenLevel
open Ch30ActualSliceLevelAtlas

section Topological
variable {M F : Type} [TopologicalSpace M] (U : Opens M) (f : M → F) (b : F)

/-- Literal inherited level inside the given open subtype. -/
abbrev ActualOpenLevel := {x : U // f x.val = b}

/-- No supplied parametrization: the actual value map to M. -/
def actualOpenLevelInclusion : ActualOpenLevel U f b → M := fun p ↦ p.val.val

theorem actual_openLevel_inclusion_range :
    Set.range (actualOpenLevelInclusion U f b) = (U : Set M) ∩ f ⁻¹' {b} := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p.val.property,p.property⟩
  · rintro ⟨hx,hfx⟩
    exact ⟨⟨⟨x,hx⟩,hfx⟩,rfl⟩

theorem actual_openLevel_inclusion_embedding : IsEmbedding (actualOpenLevelInclusion U f b) :=
  IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
end Topological

variable {E F M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (U : Opens M) (f : M → F) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) (b : F)
  (hR : ∀ p : ActualOpenLevel U f b, Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p.val.val))

local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "K" => ActualStandardLevelCoordinates E F
local notation "IK" => 𝓘(ℝ,K)
local notation "IP" => 𝓘(ℝ,F × K)
local notation "L" => ActualOpenLevel U f b
local notation "fU" => f ∘ (Subtype.val : U → M)
local notation "j" => actualOpenLevelInclusion U f b

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] in
include hf in
theorem actual_openLevel_restriction_smooth : ContMDiff IE IF ∞ fU :=
  hf.comp (contMDiff_subtype_val (I := IE))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] in
include hf hR in
theorem actual_openLevel_restricted_rank (p : L) :
    Surjective (mfderiv IE IF fU p.val) :=
  actual_openRestriction_surjective U f hf p.val (hR p)

local notation "hS" => actual_openLevel_restriction_smooth U f hf
local notation "hR₀" => actual_openLevel_restricted_rank U f hf b hR
local notation "hDim" => actual_native_fixed_level_standard_finrank fU b hR₀

/-- Use the exact ambient split-chart atlas on the literal inherited
level in the canonical open manifold U, with one uniform model K. -/
@[reducible]
def actualOpenLevelCanonicalAtlas : ChartedSpace K L :=
  actualNativeFixedLevelChartedSpace fU hS b hR₀ hDim

local notation "A" => actualOpenLevelCanonicalAtlas U f hf b hR

theorem actual_openLevel_isManifold :
    letI := A
    IsManifold IK ∞ L :=
  actual_native_fixed_level_isManifold fU hS b hR₀ hDim

theorem actual_openLevel_inclusion_smooth :
    letI := A
    ContMDiff IK IE ∞ j := by
  letI := A
  exact (contMDiff_subtype_val (I := IE)).comp
    (actual_native_fixed_level_inclusion_smooth fU hS b hR₀ hDim)

/-- The chosen chart on the actual level is the literal second
coordinate of the true native split chart, and its inverse is the
literal level-axis lifting into the original ambient manifold. -/
theorem actual_openLevel_chart_spec (p : L) :
    letI := A
    ∃ a : PartialDiffeomorph IE IP U (F × K) ∞,
      p.val ∈ a.source ∧ (∀ x ∈ a.source, (a x).1 = f x.val) ∧
      (chartAt K p).source = (Subtype.val : L → U) ⁻¹' a.source ∧
      (chartAt K p).target = (fun v ↦ (b,v)) ⁻¹' a.target ∧
      (∀ q ∈ (chartAt K p).source, chartAt K p q = (a q.val).2) ∧
      ∀ v ∈ (chartAt K p).target, j ((chartAt K p).symm v) = (a.symm (b,v)).val := by
  letI := A
  let a := actualNativeFixedLevelAmbientSplit fU hS b hR₀ hDim p
  have ha := actual_native_fixed_level_ambient_split_spec fU hS b hR₀ hDim p
  refine ⟨a,ha.1,ha.2,rfl,rfl,fun _ _ ↦ rfl,?_⟩
  intro v hv
  exact congrArg Subtype.val
    (actual_fixed_level_chart_inverse_coe fU b a.toOpenPartialHomeomorph ha.2 p v hv)

/-- At the SAME point and on the SAME atlas, the actual value
inclusion into the ORIGINAL M has injective derivative with image
the original ambient derivative kernel, not the window derivative. -/
theorem actual_openLevel_inclusion_tangent (p : L) :
    letI := A
    let J : K →L[ℝ] E := mfderiv IK IE j p
    Injective J ∧ J.toLinearMap.range =
      (mfderiv IE IF f p.val.val : E →L[ℝ] F).toLinearMap.ker := by
  letI := A
  letI : IsManifold IK ∞ L := actual_openLevel_isManifold U f hf b hR
  let j₁ : L → U := Subtype.val
  let j₂ : U → M := Subtype.val
  let J : K →L[ℝ] E := mfderiv IK IE j₁ p
  let d : E →L[ℝ] E := mfderiv IE IE j₂ p.val
  let Df : E →L[ℝ] F := mfderiv IE IF f p.val.val
  have hJ := actual_native_fixed_level_inclusion_jet_range fU hS b hR₀ hDim p
  have hd : Bijective d := actual_openInclusion_derivative_bijective U p.val
  have hj₁ : ContMDiff IK IE ∞ j₁ := actual_native_fixed_level_inclusion_smooth fU hS b hR₀ hDim
  have hj₂ : ContMDiff IE IE ∞ j₂ := contMDiff_subtype_val
  have hD : (mfderiv IK IE j p : K →L[ℝ] E) = d.comp J :=
    mfderiv_comp p (hj₂.mdifferentiableAt (by simp)) (hj₁.mdifferentiableAt (by simp))
  have hEq : (mfderiv IE IF fU p.val : E →L[ℝ] F) = Df.comp d :=
    actual_openRestriction_derivative U f hf p.val
  change Injective (mfderiv IK IE j p : K →L[ℝ] E) ∧
    (mfderiv IK IE j p : K →L[ℝ] E).toLinearMap.range = Df.toLinearMap.ker
  rw [hD]
  refine ⟨hd.1.comp hJ.1,?_⟩
  have hK : J.toLinearMap.range = (Df.comp d).toLinearMap.ker :=
    hJ.2.trans (congrArg (fun (T : E →L[ℝ] F) ↦ T.toLinearMap.ker) hEq)
  ext v
  constructor
  · rintro ⟨u,rfl⟩
    have hv : J u ∈ J.toLinearMap.range := ⟨u,rfl⟩
    rw [hK] at hv
    exact hv
  · intro hv
    obtain ⟨q,hq⟩ := hd.2 v
    have hqK : q ∈ J.toLinearMap.range := by
      rw [hK]
      change Df (d q) = 0
      rw [hq]
      exact hv
    obtain ⟨u,hu⟩ := hqK
    exact ⟨u,(congrArg d hu).trans hq⟩

#print axioms actual_openLevel_inclusion_embedding
#print axioms actual_openLevel_isManifold
#print axioms actual_openLevel_inclusion_smooth
#print axioms actual_openLevel_chart_spec
#print axioms actual_openLevel_inclusion_tangent
end CannasHarness.Smooth.Ch24ActualOpenLevel
