import CannasHarness.Chapter29LiteralBookNativeCoordinatePeriod
import CannasHarness.Chapter29LiteralBookPeriodMarkAffineOverlap
import Mathlib.Geometry.Manifold.Diffeomorph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section

open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookNativeMarkChange

open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookDiscretePeriodKernel
open CannasHarness.Chapter29LiteralBookPeriodMarkAffineOverlap
open CannasHarness.Chapter29LiteralBookAdditiveCubeCharts
open CannasHarness.Chapter29LiteralBookAdditiveNativeAtlas
open CannasHarness.Chapter29LiteralBookNativeCoordinatePeriod

variable {K F : Type} [Fintype K]
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) → ℝ)

local notation "W" => literalBookActiveRealSpace normal bound rows q
local notation "Qr" => ((K → ℝ) ⧸ W)
local notation "Qt" => literalBookAdditiveFaceQuotient normal bound rows q
local notation "ρ" => literalBookRealFacePeriodization normal bound rows q
local notation "ctr" => literalBookAdditiveNativeCenter normal bound rows q

variable {U J : Type} [Fintype U] [Fintype J]
variable (B : Module.Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hi : ∀ i, idx i ∈ rows)
  (hr : ∀ i, B (Sum.inl i) = normal (idx i))
  (ha : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hc : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

variable {U' J' : Type} [Fintype U'] [Fintype J']
variable (D : Module.Basis (U' ⊕ J') ℤ (K → ℤ))
  (idx' : U' → F)
  (hi' : ∀ i, idx' i ∈ rows)
  (hr' : ∀ i, D (Sum.inl i) = normal (idx' i))
  (ha' : ∀ i, q (fun k : K ↦ (normal (idx' i) k : ℝ)) = bound (idx' i))
  (hc' : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx')

local notation "E₁" => (J → ℝ)
local notation "E₂" => (J' → ℝ)
local notation "I₁" => modelWithCornersSelf ℝ E₁
local notation "I₂" => modelWithCornersSelf ℝ E₂
local notation "EH₁" => literalBookRealQuotientComplementContinuousEquiv normal bound rows q B idx hi hr ha hc
local notation "EH₂" => literalBookRealQuotientComplementContinuousEquiv normal bound rows q D idx' hi' hr' ha' hc'
local notation "c₁" => literalBookAdditiveCubeChart normal bound rows q B idx hi hr ha hc
local notation "c₂" => literalBookAdditiveCubeChart normal bound rows q D idx' hi' hr' ha' hc'
local notation "Atlas₁" => literalBookAdditiveNativeChartedSpace normal bound rows q B idx hi hr ha hc
local notation "Atlas₂" => literalBookAdditiveNativeChartedSpace normal bound rows q D idx' hi' hr' ha' hc'
local notation "π₁" => literalBookNativeCoordinatePeriod normal bound rows q B idx hi hr ha hc
local notation "π₂" => literalBookNativeCoordinatePeriod normal bound rows q D idx' hi' hr' ha' hc'
local notation "A" => literalBookRealMarkTransition normal bound rows q B idx hi hr ha hc D idx' hi' hr' ha' hc'

/-- The two original native period maps agree after the actual real
change of mark, because they use exactly the same real quotient and period. -/
theorem literalBookNativePeriod_changeMark (v : E₁) : π₂ (A v) = π₁ v := by
  change ρ ((EH₂).symm (EH₂ ((EH₁).symm v))) = ρ ((EH₁).symm v)
  rw [(EH₂).symm_apply_apply]

/-- On the true common domain of cubes with one identical real
center, the coordinate change has no extra period translation. -/
theorem literalBookNativeCommonCenter_changeMark (a : Qr) {v : E₁}
    (hv : v ∈ (c₁ a).target) (hAv : A v ∈ (c₂ a).target) :
    c₂ a ((c₁ a).symm v) = A v := by
  have h :
      (c₁ a).symm v = (c₂ a).symm (A v) :=
    (literalBookNativeCoordinatePeriod_eq_chart_symm normal bound rows q B idx hi hr ha hc a hv).symm.trans
      ((literalBookNativePeriod_changeMark normal bound rows q B idx hi hr ha hc D idx' hi' hr' ha' hc' v).symm.trans
        (literalBookNativeCoordinatePeriod_eq_chart_symm normal bound rows q D idx' hi' hr' ha' hc' a hAv))
  rw [h]
  exact (c₂ a).right_inv hAv

/-- Both native atlases use the very same chosen real representative
of the point. The actual coordinate germ of the same-Q identity is
therefore the original continuous linear mark change, not just an
abstract affine map on an unspecified window. -/
theorem literalBookNativeIdentity_changeMark_germ (x : Qt) :
    letI := Atlas₁
    letI := Atlas₂
    writtenInExtChartAt I₁ I₂ x (id : Qt → Qt) =ᶠ[𝓝 (extChartAt I₁ x x)] (A : E₁ → E₂) := by
  letI := Atlas₁
  letI := Atlas₂
  let a := ctr x
  have ha0 : ρ a = x := literalBookAdditiveNativeCenter_period normal bound rows q x
  have hm₁ : EH₁ a ∈ (c₁ a).target := by
    rw [literalBookAdditiveCubeChart_target]
    exact literalBookNativeCubeBox_center normal bound rows q B idx hi hr ha hc a
  have hm₂ : A (EH₁ a) ∈ (c₂ a).target := by
    rw [literalBookRealMarkTransition_on_original,literalBookAdditiveCubeChart_target]
    exact literalBookNativeCubeBox_center normal bound rows q D idx' hi' hr' ha' hc' a
  have hs : (c₁ a).symm (EH₁ a) = x :=
    (literalBookNativeCoordinatePeriod_eq_chart_symm normal bound rows q B idx hi hr ha hc a hm₁).symm.trans
      ((literalBookNativeCoordinatePeriod_on_original normal bound rows q B idx hi hr ha hc a).trans ha0)
  have hcenter : extChartAt I₁ x x = EH₁ a := by
    change c₁ a x = EH₁ a
    exact (congrArg (c₁ a) hs.symm).trans ((c₁ a).right_inv hm₁)
  rw [hcenter]
  filter_upwards [(c₁ a).open_target.mem_nhds hm₁,
    ((c₂ a).open_target.preimage (A).continuous).mem_nhds hm₂] with v hv hAv
  change c₂ a ((c₁ a).symm v) = A v
  exact literalBookNativeCommonCenter_changeMark normal bound rows q B idx hi hr ha hc
    D idx' hi' hr' ha' hc' a hv hAv

theorem literalBookNativeIdentity_changeMark_contMDiff :
    letI := Atlas₁
    letI := Atlas₂
    ContMDiff I₁ I₂ ∞ (id : Qt → Qt) := by
  letI := Atlas₁
  letI := Atlas₂
  intro x
  apply contMDiffAt_iff.mpr
  refine ⟨continuous_id.continuousAt, ?_⟩
  have h : ContDiff ℝ ∞ (A : E₁ → E₂) := (A).toContinuousLinearMap.contDiff
  exact ((h.contDiffAt).congr_of_eventuallyEq
    (literalBookNativeIdentity_changeMark_germ normal bound rows q B idx hi hr ha hc
      D idx' hi' hr' ha' hc' x)).contDiffWithinAt

set_option backward.isDefEq.respectTransparency false in
theorem literalBookNativeIdentity_changeMark_hasMFDerivAt (x : Qt) :
    letI := Atlas₁
    letI := Atlas₂
    HasMFDerivAt I₁ I₂ (id : Qt → Qt) x (A).toContinuousLinearMap := by
  letI := Atlas₁
  letI := Atlas₂
  refine ⟨continuous_id.continuousAt, ?_⟩
  exact ((A).toContinuousLinearMap.hasFDerivAt.congr_of_eventuallyEq
    (literalBookNativeIdentity_changeMark_germ normal bound rows q B idx hi hr ha hc
      D idx' hi' hr' ha' hc' x)).hasFDerivWithinAt

theorem literalBookNativeIdentity_changeMark_mfderiv (x : Qt) :
    letI := Atlas₁
    letI := Atlas₂
    mfderiv I₁ I₂ (id : Qt → Qt) x = (A).toContinuousLinearMap := by
  letI := Atlas₁
  letI := Atlas₂
  exact (literalBookNativeIdentity_changeMark_hasMFDerivAt normal bound rows q B idx hi hr ha hc
    D idx' hi' hr' ha' hc' x).mfderiv

/-- The identity of the actual phase quotient, equipped with the
two genuine independently supplied period marks on its two sides. -/
def literalBookNativeMarkDiffeomorph :
    letI := Atlas₁
    letI := Atlas₂
    Diffeomorph I₁ I₂ Qt Qt ∞ := by
  letI := Atlas₁
  letI := Atlas₂
  refine ⟨Equiv.refl Qt, ?_, ?_⟩
  · exact literalBookNativeIdentity_changeMark_contMDiff normal bound rows q B idx hi hr ha hc
      D idx' hi' hr' ha' hc'
  · exact literalBookNativeIdentity_changeMark_contMDiff normal bound rows q D idx' hi' hr' ha' hc'
      B idx hi hr ha hc

theorem literalBookNativeMarkDiffeomorph_apply (x : Qt) :
    letI := Atlas₁
    letI := Atlas₂
    literalBookNativeMarkDiffeomorph normal bound rows q B idx hi hr ha hc D idx' hi' hr' ha' hc' x = x := rfl

theorem literalBookNativeMarkDiffeomorph_symm_apply (x : Qt) :
    letI := Atlas₁
    letI := Atlas₂
    (literalBookNativeMarkDiffeomorph normal bound rows q B idx hi hr ha hc D idx' hi' hr' ha' hc').symm x = x := rfl

#print axioms literalBookNativePeriod_changeMark
#print axioms literalBookNativeCommonCenter_changeMark
#print axioms literalBookNativeIdentity_changeMark_germ
#print axioms literalBookNativeIdentity_changeMark_contMDiff
#print axioms literalBookNativeIdentity_changeMark_hasMFDerivAt
#print axioms literalBookNativeIdentity_changeMark_mfderiv
#print axioms literalBookNativeMarkDiffeomorph
#print axioms literalBookNativeMarkDiffeomorph_apply
#print axioms literalBookNativeMarkDiffeomorph_symm_apply
end CannasHarness.Chapter29LiteralBookNativeMarkChange
