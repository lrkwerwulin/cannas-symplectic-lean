import CannasHarness.Chapter29OriginalKernelPivotData
import CannasHarness.Chapter29AffineKernelMomentZero

/-! Original monomial-kernel coordinates from genuinely DERIVED
integer pivots. The nonempty carrier is witnessed by q-in-P, or is
derived internally from an actual original zero-level point. Empty P
is not silently treated as having an integral vertex. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
namespace CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter28PivotKernelTorusHomeomorph
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29OriginalKernelPivotData
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (bounds : I→ℝ) (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))

/-- Actual free selected-coordinate labels, not an assumed dimension
or newly chosen torus carrier. Finiteness follows from S.indices. -/
abbrev ActualOriginalKernelFreePhaseIndex :=
  {i : S.indices // i∉Set.range
    (actualOriginalNormalPivotData Gamma normal bounds P S hCompact q hq hPrim hCharts).index}

/-- Explicit original-kernel to standard native Circle-product
continuous group isomorphism, retaining the original subgroup topology.
Actual inverse phases are literal signed integer monomials. -/
def actualOriginalKernelTorusHomeomorph :
    (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker≃ₜ*
      (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts→Circle) := by
  classical
  let G := actualOriginalNormalPivotData Gamma normal bounds P S hCompact q hq hPrim hCharts
  letI : Fintype {i : S.indices // i∉Set.range G.index} := Fintype.ofFinite _
  let e := actualPivotIndexEquiv G.index
  have hpivot : ∀k l,actualSelectedNormalCoordinates Gamma normal G.basis S.indices (e (Sum.inl k)) l=
      if k=l then 1 else 0 := by
    intro k l
    rw [actualPivotIndexEquiv_pivot]
    change G.basis.repr (normal (G.index k).val) l=_
    rw [G.normal_value]
    simp [Basis.repr_self,Finsupp.single_apply]
  exact (actualKernelBasisHomeomorph Gamma normal S.indices Z0 G.basis).trans
    (pivotKernelTorusHomeomorph (actualSelectedNormalCoordinates Gamma normal G.basis S.indices) e hpivot)

/-- Forward coordinates are EXACTLY the original nonpivot phases. -/
theorem actualOriginalKernelTorusHomeomorph_forward
    (z : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker)
    (c : ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts) :
    actualOriginalKernelTorusHomeomorph Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts z c=z.val c.val := by
  change z.val (actualPivotIndexEquiv
    (actualOriginalNormalPivotData Gamma normal bounds P S hCompact q hq hPrim hCharts).index (Sum.inr c))=z.val c.val
  rw [actualPivotIndexEquiv_free]

/-- Full underlying inverse formula on the ORIGINAL selected phase
product, not merely inverse continuity or existence. -/
theorem actualOriginalKernelTorusHomeomorph_inverse_value
    (u : ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts→Circle) :
    let G := actualOriginalNormalPivotData Gamma normal bounds P S hCompact q hq hPrim hCharts
    letI : Fintype {i : S.indices // i∉Set.range G.index} := Fintype.ofFinite _
    ((actualOriginalKernelTorusHomeomorph Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts).symm u).val=
      pivotTorusFill (actualSelectedNormalCoordinates Gamma normal G.basis S.indices)
        (actualPivotIndexEquiv G.index) u := rfl

section FromLevel
variable (z : {z : S.indices→ℂ // actualRestrictedKernelMoment Gamma normal bounds S.indices z=0})

/-- Actual original moment covector extracted from the literal zero
point; no new P.Nonempty or vertex hypothesis is imposed. -/
def actualOriginalLevelMomentBase : D→L[ℝ]ℝ :=
  ((actual_restricted_zero_iff_feasible_covector Gamma normal bounds S.indices P S.carrier z.val).mp z.property).choose

include z in
theorem actualOriginalLevelMomentBase_mem :
    actualOriginalLevelMomentBase Gamma normal bounds P S z∈P :=
  ((actual_restricted_zero_iff_feasible_covector Gamma normal bounds S.indices P S.carrier z.val).mp z.property).choose_spec.1

/-- Raw original level-point entry constructs the isomorphism with NO
extra nonemptiness, pivot, integral splitting or connectedness witness. -/
def actualOriginalKernelTorusFromLevel :
    (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker≃ₜ*
      (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact
        (actualOriginalLevelMomentBase Gamma normal bounds P S z)
        (actualOriginalLevelMomentBase_mem Gamma normal bounds P S z) hPrim hCharts→Circle) :=
  actualOriginalKernelTorusHomeomorph Gamma normal Z0 bounds P S hCompact
    (actualOriginalLevelMomentBase Gamma normal bounds P S z)
    (actualOriginalLevelMomentBase_mem Gamma normal bounds P S z) hPrim hCharts
end FromLevel

end CannasHarness.Chapter29OriginalKernelTorusCoordinates
