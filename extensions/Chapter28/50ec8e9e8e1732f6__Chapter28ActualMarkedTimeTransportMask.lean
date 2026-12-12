import CannasHarness.Chapter28ActualHaarInvariantTransverseCutoff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Filter TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualMarkedTimeTransportMask
open CannasHarness.Chapter28ActualHaarInvariantTransverseCutoff

variable {L D Y H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [TopologicalSpace L] [ChartedSpace D L] [CompactSpace L]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
variable (A : Opens Y) (R : H→* (Y≃L[ℝ]Y))
local notation "M" => (L×A)
local notation "IE" => 𝓘(ℝ,D×Y)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance baseChart : ChartedSpace (D×Y) M := prodChartedSpace D L Y A

/-- An actual smooth unit-interval time mask for the entire compact
marked zero orbit. Outside the genuinely chosen initial-point domain
it is zero, and on a whole smaller invariant transverse neighborhood
it is one. It is intrinsic to the original marked normal space. -/
theorem exists_actualMarkedTimeTransportMask
    (hR : Continuous (fun g : H↦(R g).toContinuousLinearMap))
    (z : A) (hz : z.val=0) (V : Opens M) (hV : ∀ l : L,(l,z)∈V) :
    ∃ (χ : M→ℝ) (B : Set Y),
      ContMDiff IE IR ∞ χ ∧ IsOpen B ∧ (0:Y)∈B ∧
      (∀ (g : H)(y : Y),R g y∈B ↔ y∈B) ∧
      (∀ p : M,χ p∈Icc (0:ℝ) 1) ∧
      (∀ p : M,p∉V → χ p=0) ∧
      (∀ p : M,p.2.val∈B → p∈V ∧ χ p=1) := by
  have hSub : (univ : Set L)×ˢ{z}⊆V := by
    rintro ⟨l,y⟩ hy
    have he : y=z := mem_singleton_iff.mp hy.2
    subst y
    exact hV l
  obtain ⟨U,W,_hU,hW,hUall,hzW,hUW⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton V.isOpen hSub
  let W₀ : Set Y := (Subtype.val : A→Y) '' W
  have ho : IsOpen W₀ := A.isOpen.isOpenMap_subtype_val _ hW
  have h0 : (0:Y)∈W₀ := ⟨z,hzW (mem_singleton _),hz⟩
  obtain ⟨b,B,K,hb,hB,h0B,hBK,_hK,hKW,hbK,hOne,hInv,_hbInv⟩ :=
    exists_actualHaarInvariantTransverseCutoff R hR W₀ ho h0
  let χ : M→ℝ := fun p↦Real.smoothTransition (b p.2.val)
  have hχ : ContMDiff IE IR ∞ χ := by
    rw [modelWithCornersSelf_prod]
    exact Real.smoothTransition.contDiff.contMDiff.comp
      (hb.contMDiff.comp (contMDiff_subtype_val.comp contMDiff_snd))
  have hWto (p : M) (hp : p.2.val∈W₀) : p∈V := by
    obtain ⟨u,hu,he⟩ := hp
    have e : u=p.2 := Subtype.ext he
    exact hUW ⟨hUall (mem_univ p.1),e ▸ hu⟩
  refine ⟨χ,B,hχ,hB,h0B,hInv,fun p↦⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,?_,?_⟩
  · intro p hp
    have hb0 : b p.2.val=0 := by
      by_contra h
      exact hp (hWto p (hKW (hbK (subset_closure h))))
    change Real.smoothTransition (b p.2.val)=0
    rw [hb0,Real.smoothTransition.zero]
  · intro p hp
    refine ⟨hWto p (hKW (hBK hp)),?_⟩
    change Real.smoothTransition (b p.2.val)=1
    rw [hOne _ hp,Real.smoothTransition.one]

end CannasHarness.Chapter28ActualMarkedTimeTransportMask
