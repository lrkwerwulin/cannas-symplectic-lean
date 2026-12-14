import CannasHarness.Chapter28ActualOriginalBookMarkInputs
import CannasHarness.Chapter28ActualFullStockPairMarkEquivalence

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualFullStabilizerMarkFromRange
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualFullStockPairMarkEquivalence
open CannasHarness.Chapter28ActualOriginalBookMarkInputs

variable {N I J : Type} [Fintype N] [Fintype I]
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "C" => (I → Circle)
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N

/-- The active subtorus uses literal columns of the whole integral
mark. It has no residual finite kernel, without any supplied inverse
on a stabilizer. -/
theorem actualActiveDiskMonomial_injective (B : Basis (I ⊕ J) ℤ (N → ℤ)) :
    Injective (actualMarkedActiveDiskMonomial B) := by
  classical
  haveI : Module.Finite ℤ (N → ℤ) := Module.Finite.of_basis (Pi.basisFun ℤ N)
  letI : Finite (I ⊕ J) := Module.Finite.finite_basis B
  letI : Finite J := Finite.of_injective (Sum.inr : J → I ⊕ J) Sum.inr_injective
  letI : Fintype J := Fintype.ofFinite J
  have h (t : C) :
      actualStockOverlapPairMark B ((1 : J → Circle),t) = actualMarkedActiveDiskMonomial B t := by
    change actualBookStockFreeMonomial B (1 : J → Circle) * actualMarkedActiveDiskMonomial B t = _
    rw [map_one,one_mul]
  intro a b hab
  have h' : actualStockOverlapPairMark B ((1 : J → Circle),a) =
      actualStockOverlapPairMark B (1,b) := by rw [h,h,hab]
  exact congrArg Prod.snd ((actualStockOverlapPairMark_bijective B).1 h')

/-- Equality as embedded subgroups of the actual ambient torus supplies
the marked inverse, including an inverse continuous for the original
subtype topology. No abstract identification of stabilizers is input. -/
theorem actualActiveDiskMonomial_full_subgroup_equivalence
    (H : Subgroup G) (B : Basis (I ⊕ J) ℤ (N → ℤ))
    (hRange : range (actualMarkedActiveDiskMonomial B) = (H : Set G)) :
    ∃ e : C ≃* H, (∀ t : C, (e t).val = actualMarkedActiveDiskMonomial B t) ∧
      Continuous e ∧ Continuous e.symm := by
  let ρ := actualMarkedActiveDiskMonomial B
  have hρ (t : C) : ρ t ∈ H := by
    have ht : ρ t ∈ range (actualMarkedActiveDiskMonomial B) := mem_range_self t
    rw [hRange] at ht
    exact ht
  let f : C →* H := ρ.codRestrict H hρ
  have hi : Injective f := fun a b h ↦ actualActiveDiskMonomial_injective B
    (show ρ a = ρ b from congrArg Subtype.val h)
  have hs : Surjective f := by
    intro g
    have hg : g.val ∈ range (actualMarkedActiveDiskMonomial B) := by
      rw [hRange]
      exact g.property
    obtain ⟨t,ht⟩ := hg
    exact ⟨t,Subtype.ext ht⟩
  let e : C ≃* H := MulEquiv.ofBijective f ⟨hi,hs⟩
  have hc : Continuous e :=
    (actualMarkedActiveDiskMonomial_contMDiff B).continuous.subtype_mk _
  let L : C ≃ₜ H := Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) hc
  exact ⟨e,fun _ ↦ rfl,hc,L.symm.continuous⟩

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- This fills the exact initial-full-stabilizer interface in the
original comparison, for a genuine literal ambient range equality. -/
theorem actualInitialFullStockMark_of_exact_range [DecidableEq I]
    (ψ : SmoothAction D G E M) (p : M) (B : Basis (I ⊕ J) ℤ (N → ℤ))
    (hRange : range (actualMarkedActiveDiskMonomial B) = (ψ.stabilizer p : Set G)) :
    ActualInitialFullStockMark ψ p := by
  obtain ⟨e,he,-,-⟩ := actualActiveDiskMonomial_full_subgroup_equivalence (ψ.stabilizer p) B hRange
  exact .ofMark B e.symm (fun t ↦ he t)

/-- The stabilizer of the original smooth action, not an abstract model
for it, is a closed subset of the literal ambient stock torus. -/
theorem actualSmoothStockStabilizer_isClosed [T2Space M]
    (ψ : SmoothAction D G E M) (p : M) :
    IsClosed (ψ.stabilizer p : Set G) := by
  change IsClosed {g : G | ψ.action g p = p}
  exact isClosed_eq (ψ.smooth.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const

#print axioms actualActiveDiskMonomial_injective
#print axioms actualActiveDiskMonomial_full_subgroup_equivalence
#print axioms actualInitialFullStockMark_of_exact_range
#print axioms actualSmoothStockStabilizer_isClosed
end CannasHarness.Chapter28ActualFullStabilizerMarkFromRange
