import CannasHarness.Chapter30ActualParametricPencilNondegeneracy
import CannasHarness.Chapter28ActualInvariantConvexTubeCore
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualMarkedUniformAffinePencil
open CannasHarness.Smooth CannasHarness.Smooth.Ch30ActualCircleCoupling
open CannasHarness.Chapter28ActualInvariantConvexTubeCore

variable {D Y L : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [TopologicalSpace L] [ChartedSpace D L] [IsManifold 𝓘(ℝ,D) ∞ L] [CompactSpace L]
variable (A : Opens Y)
local notation "E" => (D×Y)
local notation "M" => (L×A)
local notation "IE" => 𝓘(ℝ,E)
local notation "Alt" => (E[⋀^Fin 2]→L[ℝ]ℝ)
local instance pencilProductChart : ChartedSpace E M := prodChartedSpace D L Y A
local instance pencilProductSmooth : IsManifold IE ∞ M := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=𝓘(ℝ,D)) (I':=𝓘(ℝ,Y)) (n:=∞) L A

/-- The entire original compact marked zero orbit has one common
transverse neighborhood for the actual pencil on the buffered
time strip. No uniform width or nondegeneracy away from zero is given. -/
theorem exists_actualMarkedUniformAffinePencilWindow
    (z : A) (ω₀ ω₁ : Form E M 2) (h₀ : ω₀.IsSmooth) (h₁ : ω₁.IsSmooth)
    (hmatch : ∀ l : L,ω₁ (l,z)=ω₀ (l,z))
    (hND : ∀ l : L,actualNativeLeftNondegenerate (show Alt from ω₀ (l,z))) :
    ∃ V : Set A,IsOpen V ∧ z∈V ∧ ∀ s∈Icc (-1:ℝ) 2,∀ l : L,∀ y∈V,
      actualNativeLeftNondegenerate (show Alt from actualNativeCouplingAffine ω₀ ω₁ s (l,y)) := by
  let S : Set (ℝ×M) :=
    {q | actualNativeLeftNondegenerate (show Alt from actualNativeCouplingAffine ω₀ ω₁ q.1 q.2)}
  let f : (ℝ×L)×A→ℝ×M := fun q↦(q.1.1,(q.1.2,q.2))
  have hf : Continuous f := (continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hS : IsOpen S := actual_native_affine_pencil_nondegenerate_isOpen ω₀ ω₁ h₀ h₁
  let K : Set (ℝ×L) := Icc (-1:ℝ) 2 ×ˢ univ
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hSub : K×ˢ{z}⊆f ⁻¹' S := by
    rintro ⟨⟨s,l⟩,y⟩ hy
    have he : y=z := mem_singleton_iff.mp hy.2
    subst y
    have hω : (show Alt from actualNativeCouplingAffine ω₀ ω₁ s (l,z))=ω₀ (l,z) := by
      change ((1-s)•(show Alt from ω₀ (l,z))+s•(show Alt from ω₁ (l,z)))=ω₀ (l,z)
      rw [hmatch,←add_smul,sub_add_cancel,one_smul]
    change actualNativeLeftNondegenerate (show Alt from actualNativeCouplingAffine ω₀ ω₁ s (l,z))
    rw [hω]
    exact hND l
  obtain ⟨U,V,_hU,hV,hKU,hzV,hProd⟩ :=
    generalized_tube_lemma hK isCompact_singleton (hS.preimage hf) hSub
  refine ⟨V,hV,hzV (mem_singleton _),?_⟩
  intro s hs l y hy
  have hm : ((s,l),y)∈U×ˢV := ⟨hKU ⟨hs,mem_univ _⟩,hy⟩
  exact hProd hm

/-- Uniform regularity on an actual full compact-stabilizer-invariant
convex subtube, in the prescribed real transverse subspace with
its original linear action. The smaller core is constructed. -/
theorem exists_actualMarkedInvariantConvexPencilWindow
    {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Group H] [TopologicalSpace H] [CompactSpace H]
    (R : H→* (F≃L[ℝ]F)) (W : Submodule ℝ F) [FiniteDimensional ℝ W]
    (hW : ∀ (g : H)(w : W),R g w.val∈W)
    (hC : Continuous (fun g : H↦(R g).toContinuousLinearMap))
    (U : Opens W) (z : U) (hz : z.val=0)
    (ω₀ ω₁ : Form (D×W) (L×U) 2) (h₀ : ω₀.IsSmooth) (h₁ : ω₁.IsSmooth)
    (hmatch : ∀ l : L,ω₁ (l,z)=ω₀ (l,z))
    (hND : ∀ l : L,actualNativeLeftNondegenerate
      (show (D×W)[⋀^Fin 2]→L[ℝ]ℝ from ω₀ (l,z))) :
    letI := actualLinearTransverseAction R W hW
    ∃ B : Opens W, Convex ℝ (B:Set W) ∧ (0:W)∈B ∧ B≤U ∧
      (∀ (g : H)(y : W),g•y∈B ↔ y∈B) ∧
      ∀ s∈Icc (-1:ℝ) 2,∀ l : L,∀ y : U,y.val∈B →
        actualNativeLeftNondegenerate (show (D×W)[⋀^Fin 2]→L[ℝ]ℝ from
          actualNativeCouplingAffine ω₀ ω₁ s (l,y)) := by
  letI := actualLinearTransverseAction R W hW
  obtain ⟨V,hV,hzV,hReg⟩ := exists_actualMarkedUniformAffinePencilWindow U z ω₀ ω₁ h₀ h₁ hmatch hND
  let V₀ : Set W := (Subtype.val : U→W) '' V
  have hV₀ : IsOpen V₀ := U.isOpen.isOpenMap_subtype_val _ hV
  have h0 : (0:W)∈V₀ := ⟨z,hzV,hz⟩
  obtain ⟨B,hB,hConv,hzB,hBV,hInv,_⟩ :=
    exists_actualInvariantConvexTransverseCore R W hW hC V₀ hV₀ h0
  refine ⟨⟨B,hB⟩,hConv,hzB,?_,hInv,?_⟩
  · intro y hy
    obtain ⟨x,_,hxy⟩ := hBV hy
    exact hxy ▸ x.property
  · intro s hs l y hy
    obtain ⟨x,hx,hxy⟩ := hBV hy
    have e : x=y := Subtype.ext hxy
    exact hReg s hs l y (e ▸ hx)

end CannasHarness.Chapter28ActualMarkedUniformAffinePencil
