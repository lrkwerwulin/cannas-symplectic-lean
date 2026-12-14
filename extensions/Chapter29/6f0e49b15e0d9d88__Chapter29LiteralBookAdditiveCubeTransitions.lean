import CannasHarness.Chapter29LiteralBookAdditiveCubeCharts
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1450000
noncomputable section

open Set Filter Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAdditiveCubeTransitions

open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookDiscretePeriodKernel
open CannasHarness.Chapter29LiteralBookPeriodSmallCube
open CannasHarness.Chapter29LiteralBookPeriodBranchOverlap
open CannasHarness.Chapter29LiteralBookAdditiveCubeCharts

variable {K F : Type} [Fintype K]
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) → ℝ)

local notation "W" => literalBookActiveRealSpace normal bound rows q
local notation "Qr" => ((K → ℝ) ⧸ W)
local notation "Qt" => literalBookAdditiveFaceQuotient normal bound rows q
local notation "ρ" => literalBookRealFacePeriodization normal bound rows q
local notation "Dρ" => (ρ).ker

variable {U J : Type} [Fintype U] [Fintype J]
variable (B : Module.Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hIdx : ∀ i, idx i ∈ rows)
  (hRow : ∀ i, B (Sum.inl i) = normal (idx i))
  (hActive : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hCover : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

local notation "E" => (J → ℝ)
local notation "EH" => literalBookRealQuotientComplementContinuousEquiv normal bound rows q B idx hIdx hRow hActive hCover
local notation "V" => literalBookPeriodCubeTarget normal bound rows q B idx hIdx hRow hActive hCover
local notation "Chart" => literalBookAdditiveCubeChart normal bound rows q B idx hIdx hRow hActive hCover
local notation "r₀" => ((1 / 8 : ℝ))
local notation "hs₀" => literalBookNativeCubeRadius_small
local notation "O" => literalBookPeriodBranchOverlap normal bound rows q B idx hIdx hRow hActive hCover
  B idx hIdx hRow hActive hCover
local notation "L" => literalBookPeriodOverlapLiftLeft normal bound rows q B idx hIdx hRow hActive hCover
  B idx hIdx hRow hActive hCover
local notation "R" => literalBookPeriodOverlapLiftRight normal bound rows q B idx hIdx hRow hActive hCover
  B idx hIdx hRow hActive hCover
local notation "δ" => literalBookPeriodOverlapShift normal bound rows q B idx hIdx hRow hActive hCover
  B idx hIdx hRow hActive hCover

/-- Literally the composition of native partial charts, not a
specified affine surrogate. -/
def literalBookAdditiveCubeChange (a b : Qr) : OpenPartialHomeomorph E E :=
  (Chart a).symm.trans (Chart b)

local notation "T" => literalBookAdditiveCubeChange normal bound rows q B idx hIdx hRow hActive hCover

theorem literalBookAdditiveCubeChange_source_mem (a b : Qr) {z : E} (hz : z ∈ (T a b).source) :
    z ∈ (Chart a).target ∧ (Chart a).symm z ∈ (Chart b).source := by
  rw [literalBookAdditiveCubeChange,OpenPartialHomeomorph.trans_source] at hz
  exact hz

theorem literalBookAdditiveCubeChange_target_phase (a b : Qr) {z : E} (hz : z ∈ (T a b).source) :
    (Chart a).symm z ∈ O a b r₀ r₀ := by
  have ⟨h₁,h₂⟩ := literalBookAdditiveCubeChange_source_mem normal bound rows q B idx hIdx hRow hActive hCover a b hz
  have hL := (Chart a).map_target h₁
  rw [literalBookAdditiveCubeChart_source] at hL h₂
  exact ⟨hL,h₂⟩

/-- The actual point of the common period image corresponding
to a point where this native chart composition is defined. -/
def literalBookAdditiveCubeChange_overlapPoint (a b : Qr) (z : (T a b).source) : O a b r₀ r₀ :=
  ⟨(Chart a).symm (z : E),literalBookAdditiveCubeChange_target_phase normal bound rows q B idx hIdx hRow hActive hCover
    a b z.property⟩

local notation "P" => literalBookAdditiveCubeChange_overlapPoint normal bound rows q B idx hIdx hRow hActive hCover

theorem literalBookAdditiveCubeChange_exact_at (a b : Qr) (z : (T a b).source) :
    T a b (z : E) = (z : E) + EH (δ a b r₀ r₀ hs₀ hs₀ (P a b z) : Qr) := by
  let v := P a b z
  have hz := (literalBookAdditiveCubeChange_source_mem normal bound rows q B idx hIdx hRow hActive hCover
    a b z.property).1
  have h₁ : Chart a (v : Qt) = (z : E) := (Chart a).right_inv hz
  have h₂ : Chart a (v : Qt) = EH (L a b r₀ r₀ hs₀ v) :=
    literalBookAdditiveCubeChart_apply normal bound rows q B idx hIdx hRow hActive hCover a
      ⟨(v : Qt),v.property.1⟩
  have h₃ : T a b (z : E) = EH (R a b r₀ r₀ hs₀ v) :=
    literalBookAdditiveCubeChart_apply normal bound rows q B idx hIdx hRow hActive hCover b
      ⟨(v : Qt),v.property.2⟩
  rw [h₃,literalBookPeriodOverlapLiftRight_eq_left_add_shift normal bound rows q B idx hIdx hRow hActive hCover
    B idx hIdx hRow hActive hCover a b r₀ r₀ hs₀ hs₀ v,map_add,← h₂,h₁]

/-- Around every point of the actual transition source there is an
open patch on which the actual native change is one precise period
translation, in the same mark on the two charts. -/
theorem literalBookAdditiveCubeChange_locally_exact_translation (a b : Qr) {z : E} (hz : z ∈ (T a b).source) :
    ∃ U : Set E, ∃ d : Dρ, IsOpen U ∧ z ∈ U ∧ U ⊆ (T a b).source ∧
      EqOn (T a b) (fun w => w + EH (d : Qr)) U := by
  let v := P a b ⟨z,hz⟩
  obtain ⟨O',ho,hv,_,hd⟩ :=
    literalBookPeriodOverlapShift_ambient_open normal bound rows q B idx hIdx hRow hActive hCover
      B idx hIdx hRow hActive hCover a b r₀ r₀ hs₀ hs₀ v
  let U := (T a b).source ∩ ((Chart a).symm : E → Qt) ⁻¹' O'
  have hc : ContinuousOn (Chart a).symm (T a b).source := (Chart a).symm.continuousOn.mono
    (fun x hx => (literalBookAdditiveCubeChange_source_mem normal bound rows q B idx hIdx hRow hActive hCover a b hx).1)
  refine ⟨U,δ a b r₀ r₀ hs₀ hs₀ v,hc.isOpen_inter_preimage (T a b).open_source ho,
    ⟨hz,hv⟩,inter_subset_left,?_⟩
  intro w hw
  let w' : (T a b).source := ⟨w,hw.1⟩
  have heq : δ a b r₀ r₀ hs₀ hs₀ (P a b w') = δ a b r₀ r₀ hs₀ hs₀ v :=
    hd (P a b w') hw.2
  have hc' := literalBookAdditiveCubeChange_exact_at normal bound rows q B idx hIdx hRow hActive hCover a b w'
  rw [heq] at hc'
  exact hc'

theorem literalBookAdditiveCubeChange_contDiffOn (a b : Qr) :
    ContDiffOn ℝ ∞ (T a b) (T a b).source := by
  apply contDiffOn_of_locally_contDiffOn
  intro z hz
  obtain ⟨U,d,ho,hmem,_,heq⟩ :=
    literalBookAdditiveCubeChange_locally_exact_translation normal bound rows q B idx hIdx hRow hActive hCover a b hz
  refine ⟨U,ho,hmem,?_⟩
  exact (contDiff_id.add (contDiff_const (c := EH (d : Qr)))).contDiffOn.congr (fun w hw => heq hw.2)

theorem literalBookAdditiveCubeChange_symm_contDiffOn (a b : Qr) :
    ContDiffOn ℝ ∞ (T a b).symm (T a b).target := by
  change ContDiffOn ℝ ∞ (T a b).symm (T a b).symm.source
  have h : (T a b).symm = T b a := by
    rw [literalBookAdditiveCubeChange,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm]
    rfl
  rw [h]
  exact literalBookAdditiveCubeChange_contDiffOn normal bound rows q B idx hIdx hRow hActive hCover b a

theorem literalBookAdditiveCubeChange_hasFDerivAt (a b : Qr) {z : E} (hz : z ∈ (T a b).source) :
    HasFDerivAt (T a b) (ContinuousLinearMap.id ℝ E) z := by
  obtain ⟨U,d,ho,hmem,_,heq⟩ :=
    literalBookAdditiveCubeChange_locally_exact_translation normal bound rows q B idx hIdx hRow hActive hCover a b hz
  have h : HasFDerivAt (fun w : E => w + EH (d : Qr)) (ContinuousLinearMap.id ℝ E) z :=
    (hasFDerivAt_id z).add_const _
  have hm : ∀ᶠ w in 𝓝 z, w ∈ U := ho.mem_nhds hmem
  exact h.congr_of_eventuallyEq (hm.mono (fun _ hw => heq hw))

#print axioms literalBookAdditiveCubeChange_source_mem
#print axioms literalBookAdditiveCubeChange_target_phase
#print axioms literalBookAdditiveCubeChange_exact_at
#print axioms literalBookAdditiveCubeChange_locally_exact_translation
#print axioms literalBookAdditiveCubeChange_contDiffOn
#print axioms literalBookAdditiveCubeChange_symm_contDiffOn
#print axioms literalBookAdditiveCubeChange_hasFDerivAt
end CannasHarness.Chapter29LiteralBookAdditiveCubeTransitions
