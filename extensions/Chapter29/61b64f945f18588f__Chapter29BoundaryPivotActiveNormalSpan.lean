import CannasHarness.Chapter29ActualBoundaryPivotEquivariant
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29BoundaryPivotActiveNormalSpan
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29ActiveRealNormalKernel
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalResidualTorusAction
open CannasHarness.Chapter29ActualBoundaryPivotData
open CannasHarness.Chapter29ActualBoundaryPivotOpenSlice
open CannasHarness.Chapter29ActualBoundaryPivotQuotientChart
open CannasHarness.Chapter29ActualBoundaryPivotMarking
open CannasHarness.Chapter29ActualBoundaryPivotEquivariant
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma P p))

/-- Span inside the ORIGINAL Lie parameter space of all the ACTUAL
active facet normals. No chart or adapted basis occurs in the definition. -/
def actualActiveOriginalNormalSpan (xi : D→L[ℝ]ℝ) : Submodule ℝ D :=
  Submodule.span ℝ {v : D | ∃i : S.indices,xi (normal i.val).val=bounds i.val∧(normal i.val).val=v}
local notation "spanA" => actualActiveOriginalNormalSpan Gamma normal bounds P S
variable {xi : D→L[ℝ]ℝ} (B : ActualBoundaryPivotData (n:=n) Gamma normal bounds P S xi)
local notation "R" => actualPeriodBasisRealExtension Gamma Z0 R0 h0 B.pivot.basis

omit [FiniteDimensional ℝ D] in
theorem actualBoundaryPivotRealBasis_normal (i : Fin n) : (R) i=(normal (B.pivot.index i).val).val :=
  (actualPeriodBasisRealExtension_value Gamma Z0 R0 h0 B.pivot.basis i).trans
    (congrArg Subtype.val (B.pivot.normal_value i)).symm

omit [FiniteDimensional ℝ D] in
/-- The actual entire active normal span, in ANY such true pivot
frame, is exactly the coordinate subspace on the actual active pivots. -/
theorem actualActiveOriginalNormalSpan_iff_pivot_coords (v : D) :
    v∈spanA xi ↔ ∀k : Fin n,xi (normal (B.pivot.index k).val).val≠bounds (B.pivot.index k).val→(R).coord k v=0 := by
  classical
  constructor
  · intro hv k hk
    have hh : spanA xi≤LinearMap.ker ((R).coord k) := by
      apply Submodule.span_le.mpr
      rintro d ⟨i,hi,rfl⟩
      obtain ⟨j,hj⟩ := B.active_covered i hi
      have hne : j≠k := by
        intro he
        subst j
        exact hk (hj.symm ▸ hi)
      change (R).coord k (normal i.val).val=0
      rw [←hj,←actualBoundaryPivotRealBasis_normal Gamma normal bounds Z0 R0 h0 P S B]
      simp [Basis.coord_apply,Basis.repr_self,Ne.symm hne]
    exact hh hv
  · intro hv
    rw [←(R).sum_repr v]
    apply Submodule.sum_mem
    intro k _
    by_cases hk : xi (normal (B.pivot.index k).val).val=bounds (B.pivot.index k).val
    · apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨B.pivot.index k,hk,(actualBoundaryPivotRealBasis_normal Gamma normal bounds Z0 R0 h0 P S B k).symm⟩
    · have hz : (R).repr v k=0 := hv k hk
      rw [hz,zero_smul]
      exact Submodule.zero_mem _

local notation "TR" => Fin n→Circle
local notation "W" => actualBoundaryPivotWindow Gamma normal bounds Z0 R0 h0 P S B
local notation "secQ" => actualBoundaryQuotientSection Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
local notation "rotate" => actualBoundaryPivotRotate Gamma normal bounds Z0 R0 h0 P S B
local notation "mark" => actualBoundaryPivotResidualMarking Gamma normal bounds P S hCompact q hq hPrim hCharts B
local notation "resAct" => actualResidualTorusAction Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts

/-- Actual stabilizer of a point in the canonical pivot chart, in the
literal checked full torus marking. Nonzero coordinates are fixed only
by the identity phase, with no condition at true zeros. -/
theorem actualBoundaryPivotSection_stabilizer_iff (t : TR) (w : W) :
    resAct (mark t) (secQ w).val=(secQ w).val↔∀k : Fin n,w.val k≠0→t k=1 := by
  rw [←actualBoundaryPivotQuotientSection_equivariant]
  have hE : (secQ (rotate t w)).val=(secQ w).val↔rotate t w=w := by
    constructor
    · intro h
      have hh : secQ (rotate t w)=secQ w := Subtype.ext h
      have hh' := congrArg (actualBoundaryQuotientRead Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B) hh
      simpa only [actualBoundaryQuotientRead_section] using hh'
    · intro h;exact congrArg (fun z : W↦(secQ z).val) h
  rw [hE]
  constructor
  · intro h k hk
    have he := congrArg (fun v : W↦v.val k) h
    change (t k : ℂ)*w.val k=w.val k at he
    apply Circle.coe_injective
    apply mul_right_cancel₀ hk
    simpa only [Circle.coe_one,one_mul] using he
  · intro h
    apply Subtype.ext
    funext k
    change (t k : ℂ)*w.val k=w.val k
    by_cases hk : w.val k=0
    · rw [hk,mul_zero]
    · simp [h k hk]
end CannasHarness.Chapter29BoundaryPivotActiveNormalSpan
