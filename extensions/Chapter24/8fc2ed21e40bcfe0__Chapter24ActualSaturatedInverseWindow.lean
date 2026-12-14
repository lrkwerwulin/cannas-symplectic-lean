import CannasHarness.Chapter24ActualFirstLevelSaturation

/-! Shrink the same saturated slice to a product rectangle of the
same native IFT chart. Retain the literal witness for every (1,v). -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualSaturatedInverseWindow

open Ch24ActualSliceComplement Ch24ActualNativeSliceParameter Ch24ActualFreeActionSlice
open Ch24ActualSaturatedSlice

/-- Actual open subset `H × B` of the actual product. -/
def nativeSaturatedProductDomain {H F : Type} [TopologicalSpace H] [TopologicalSpace F]
    (B : Opens F) : Opens (H × F) :=
  ⟨univ ×ˢ (B : Set F),isOpen_univ.prod B.isOpen⟩

variable {C K H M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [Group H] [TopologicalSpace H] [CompactSpace H] [ChartedSpace C H] [IsManifold 𝓘(ℝ,C) ∞ H]
  [TopologicalSpace M] [T2Space M] [ChartedSpace K M] [IsManifold 𝓘(ℝ,K) ∞ M]
  (α : SmoothAction C H K M) (p : M)

local notation "S" => nativeActionSliceGenerator α p
local notation "V" => actualSliceComplement S
local notation "ι" => Submodule.subtypeL (actualSliceComplement S)
local notation "Φ" => nativeActionSliceMap α p ι
local notation "σ" => nativeSliceParameter p ι
local notation "U" => nativeActionSliceDomain (H := H) p ι
local notation "IV" => 𝓘(ℝ,C × V)
local notation "IK" => 𝓘(ℝ,K)

/-- A smaller saturated open image using the very same Φ, with
a genuine local inverse witness over (1,v) for each v in the new window. -/
theorem native_actionSaturated_inverse_window
    (hS : Injective S) (hf : ∀ g : H, α.action g p = p → g = 1) :
    letI := nativeActionSliceProductCharts C H V
    ∃ (e : PartialDiffeomorph IV IK U M ∞) (B : Opens V) (R : Opens M),
      (0 : V) ∈ (B : Set V) ∧ B ≤ nativeSliceDomain p ι ∧
      (∀ z ∈ e.source, e z = Φ z.val) ∧
      (∀ v ∈ (B : Set V), ∃ z : U, z ∈ e.source ∧ z.val = ((1 : H),v)) ∧
      (R : Set M) = Φ '' (nativeSaturatedProductDomain (H := H) B : Set (H × V)) ∧
      InjOn Φ (nativeSaturatedProductDomain (H := H) B : Set (H × V)) := by
  letI := nativeActionSliceProductCharts C H V
  obtain ⟨e,he,_,heΦ,_⟩ := native_free_actionSlice_localInverse α p hS
  obtain ⟨_,B₁,_,_,hB₁,hz₁,hDom₁,_,_,hInj₁,_,_,_⟩ :=
    native_actionSlice_saturated_open_injective α p hS hf
  let i : U → H × V := Subtype.val
  let I : Set (H × V) := i '' e.source
  have hI : IsOpen I := (U).isOpen.isOpenMap_subtype_val _ e.open_source
  have hIc : ((1 : H),(0 : V)) ∈ I := ⟨nativeActionSliceCenter α p,he,rfl⟩
  obtain ⟨P,B₀,hP,hP₀,hB₀,hz₀,hPB⟩ := mem_nhds_prod_iff'.mp (hI.mem_nhds hIc)
  let B : Opens V := ⟨B₁ ∩ B₀,hB₁.inter hB₀⟩
  have hPI : P ×ˢ (B : Set V) ⊆ I := fun z hz ↦ hPB ⟨hz.1,hz.2.2⟩
  have hOpenBase : IsOpen (Φ '' (P ×ˢ (B : Set V))) := by
    let U₀ := i ⁻¹' (P ×ˢ (B : Set V))
    have hU₀ : IsOpen U₀ := (hP.prod B.isOpen).preimage continuous_subtype_val
    have hU₁ : U₀ ⊆ e.source := by
      intro q hq
      obtain ⟨r,hr,heq⟩ := hPI hq
      exact (Subtype.val_injective heq) ▸ hr
    have him : e '' U₀ = Φ '' (P ×ˢ (B : Set V)) := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨i z,hz,(heΦ z (hU₁ hz)).symm⟩
      · rintro ⟨z,hz,rfl⟩
        obtain ⟨q,hq,heq⟩ := hPI hz
        refine ⟨q,?_,(heΦ q hq).trans (congrArg Φ heq)⟩
        change i q ∈ P ×ˢ (B : Set V)
        rw [heq]
        exact hz
    rw [← him]
    exact e.toOpenPartialHomeomorph.isOpen_image_of_subset_source hU₀ hU₁
  let T := nativeSaturatedProductDomain (H := H) B
  let Y := Φ '' (T : Set (H × V))
  have hY : Y = ⋃ g : H, α.action g '' (Φ '' (P ×ˢ (B : Set V))) := by
    ext y
    constructor
    · rintro ⟨⟨g,v⟩,hv,rfl⟩
      exact mem_iUnion.mpr ⟨g,Φ (1,v),⟨(1,v),⟨hP₀,hv.2⟩,rfl⟩,
        congrArg (α.action g) (α.one (σ v))⟩
    · intro hy
      obtain ⟨g,x,⟨⟨h,v⟩,hv,rfl⟩,rfl⟩ := mem_iUnion.mp hy
      exact ⟨(g*h,v),⟨mem_univ _,hv.2⟩,α.mul g h (σ v)⟩
  have hYO : IsOpen Y := by
    rw [hY]
    exact isOpen_iUnion (fun g ↦ (nativeActionTranslate α g).isOpenMap _ hOpenBase)
  let R : Opens M := ⟨Y,hYO⟩
  have hBase (v : V) (hv : v ∈ (B : Set V)) : ∃ z : U, z ∈ e.source ∧ z.val = ((1 : H),v) :=
    hPI (show ((1 : H),v) ∈ P ×ˢ (B : Set V) from ⟨hP₀,hv⟩)
  have hSubset : (T : Set (H × V)) ⊆ (univ ×ˢ B₁) :=
    fun _ hz ↦ ⟨mem_univ _,hz.2.1⟩
  have hInj : InjOn Φ (T : Set (H × V)) := hInj₁.mono hSubset
  exact ⟨e,B,R,⟨hz₁,hz₀⟩,fun _ hv ↦ hDom₁ hv.1,heΦ,hBase,rfl,hInj⟩

#print axioms native_actionSaturated_inverse_window
end CannasHarness.Smooth.Ch24ActualSaturatedInverseWindow

