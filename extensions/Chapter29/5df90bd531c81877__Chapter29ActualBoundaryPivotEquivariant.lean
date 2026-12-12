import CannasHarness.Chapter29ActualBoundaryPivotMarking
import CannasHarness.Chapter29BookUnitPeriod
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29ActualBoundaryPivotEquivariant
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalFullTorusQuotientAction
open CannasHarness.Chapter29OriginalResidualTorusAction
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter29ActiveRealNormalKernel
open CannasHarness.Chapter29BookUnitPeriod
open CannasHarness.Chapter29ActualBoundaryPivotData
open CannasHarness.Chapter29ActualBoundaryPivotOpenSlice
open CannasHarness.Chapter29ActualBoundaryPivotQuotientChart
open CannasHarness.Chapter29ActualBoundaryPivotMarking
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma P p))
  {xi : D→L[ℝ]ℝ} (B : ActualBoundaryPivotData (n:=n) Gamma normal bounds P S xi)
local notation "NN" => ActualBoundaryNonpivot Gamma normal bounds P S B
local notation "E" => actualPivotIndexEquiv B.pivot.index
local notation "TR" => Fin n→Circle
local notation "X0" => Fin n→ℂ
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices
local notation "pi0" => actualOriginalZeroQuotientProjection Gamma normal bounds Z0 P S
local notation "W" => actualBoundaryPivotWindow Gamma normal bounds Z0 R0 h0 P S B
local notation "M" => actualBoundaryPivotMoment Gamma normal bounds Z0 R0 h0 P S B
local notation "fill" => actualBoundaryPivotFill Gamma normal bounds Z0 R0 h0 P S B
local notation "secZ" => actualBoundaryPivotZeroSection Gamma normal bounds Z0 R0 h0 P S B
local notation "secQ" => actualBoundaryQuotientSection Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
local notation "emb" => actualBoundaryPivotPhaseEmbed Gamma normal bounds P S B
local notation "pr0" => actualResidualTorusProjection Gamma normal bounds P S hCompact q hq hPrim hCharts
local notation "mark" => actualBoundaryPivotResidualMarking Gamma normal bounds P S hCompact q hq hPrim hCharts B
local notation "resAct" => actualResidualTorusAction Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts

theorem actualBoundaryPivotMoment_phaseInvariant (t : TR) (w : X0) : M (t•w)=M w := by
  apply actualBoundaryPivotMoment_eq_of_pivot_norms Gamma normal bounds Z0 R0 h0 P S B
  intro k
  change Complex.normSq ((t k : ℂ)*w k)=_
  rw [Complex.normSq_mul,Circle.normSq_coe,one_mul,actualBoundaryPivotMoment_normal]
  ring

/-- The genuine open complex-coordinate window is invariant under
the full literal standard coordinate product of Circles. -/
def actualBoundaryPivotRotate (t : TR) (w : W) : W :=
  ⟨t•w.val,fun i↦by
    rw [actualBoundaryPivotMoment_phaseInvariant];exact w.property i⟩
local notation "pRot" => actualBoundaryPivotRotate Gamma normal bounds Z0 R0 h0 P S B

theorem actualBoundaryPivotFill_equivariant (t : TR) (w : X0) : fill (t•w)=emb t•fill w := by
  funext j
  obtain ⟨k|i,rfl⟩ := (E).surjective j
  · rw [actualPivotIndexEquiv_pivot]
    change fill (t•w) (B.pivot.index k)=(emb t (B.pivot.index k) : ℂ)*fill w (B.pivot.index k)
    rw [actualBoundaryPivotFill_pivot,actualBoundaryPivotFill_pivot,actualBoundaryPivotPhaseEmbed_pivot]
    rfl
  · rw [actualPivotIndexEquiv_free]
    change fill (t•w) i.val=(emb t i.val : ℂ)*fill w i.val
    rw [actualBoundaryPivotFill_nonpivot,actualBoundaryPivotFill_nonpivot,actualBoundaryPivotPhaseEmbed_nonpivot,
      actualBoundaryPivotMoment_phaseInvariant]
    simp

theorem actualBoundaryPivotZeroSection_equivariant (t : TR) (w : W) :
    secZ (pRot t w)=actualKernelZeroRotation Gamma normal bounds S.indices (emb t) (secZ w) :=
  Subtype.ext (actualBoundaryPivotFill_equivariant Gamma normal bounds Z0 R0 h0 P S B t w.val)

/-- Actual local chart inverse intertwines the standard coordinate
rotations and the ORIGINAL whole residual torus via the actual
native group marking. It is not just equivariance over the free locus. -/
theorem actualBoundaryPivotQuotientSection_equivariant (t : TR) (w : W) :
    (secQ (pRot t w)).val=resAct (mark t) (secQ w).val := by
  change pi0 (secZ (pRot t w))=resAct (pr0 (emb t)) (pi0 (secZ w))
  rw [←actualResidualTorusAction_factor Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts,
    actualFullTorusQuotientAction_projection,actualBoundaryPivotZeroSection_equivariant]

local notation "BZ" => (actualOriginalNormalPivotData Gamma normal bounds P S hCompact q hq hPrim hCharts).basis
local notation "RG" => actualResidualRealBasis Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "RB" => actualPeriodBasisRealExtension Gamma Z0 R0 h0 B.pivot.basis
local notation "AG" => actualSelectedNormalCoordinates Gamma normal BZ S.indices

/-- The integer pivot column in the original output marking is exactly
the corresponding real coordinate of this local integral normal. -/
theorem actualBoundaryPivotMarking_column (k l : Fin n) :
    (AG (B.pivot.index k) l : ℝ)=(RG).coord l ((RB) k) := by
  let a := normal (B.pivot.index k).val
  have hr (i : Fin n) : (RG) i=((BZ) i).val :=
    actualPeriodBasisRealExtension_value Gamma Z0 R0 h0 BZ i
  have hv : a.val=(RB) k :=
    (congrArg Subtype.val (B.pivot.normal_value k)).trans
      (actualPeriodBasisRealExtension_value Gamma Z0 R0 h0 B.pivot.basis k).symm
  have hs : a.val=∑i : Fin n,((BZ).repr a i : ℝ)•(RG) i := by
    have h := congrArg (fun b : Gamma↦Gamma.subtype b) ((BZ).sum_repr a)
    simpa only [map_sum,map_zsmul,AddSubgroup.subtype_apply,←Int.cast_smul_eq_zsmul ℝ,hr] using h.symm
  change ((BZ).repr a l : ℝ)=(RG).coord l ((RB) k)
  have hc := congrArg ((RG).coord l) (hv.symm.trans hs)
  simpa [map_sum,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply] using hc.symm

/-- Exact unit-period angular calibration for EVERY original direction:
local pivot angles use the ACTUAL lattice basis, and their marking
gives precisely the previously verified book exponential. -/
theorem actualBoundaryPivotMarking_book_exp (v : D) (t : ℝ) :
    mark (nativeProductExp (fun k : Fin n↦2*Real.pi*t*(RB).coord k v))=
      actualBookResidualParameterExp Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v t := by
  let x : Fin n→ℝ := fun k↦2*Real.pi*t*(RB).coord k v
  let lift : S.indices→ℝ := fun j↦Sum.elim x (fun _ : NN↦0) ((E).symm j)
  have hx (k : Fin n) : lift (E (Sum.inl k))=x k := by simp only [lift,Equiv.symm_apply_apply,Sum.elim_inl]
  have h0x (i : NN) : lift (E (Sum.inr i))=0 := by simp only [lift,Equiv.symm_apply_apply,Sum.elim_inr]
  have hxp (k : Fin n) : lift (B.pivot.index k)=x k := by simpa only [actualPivotIndexEquiv_pivot] using hx k
  have hxf (i : NN) : lift i.val=0 := by simpa only [actualPivotIndexEquiv_free] using h0x i
  have hl : emb (nativeProductExp x)=nativeProductExp lift := by
    funext j
    obtain ⟨k|i,rfl⟩ := (E).surjective j
    · simp only [nativeProductExp,actualPivotIndexEquiv_pivot,hxp,actualBoundaryPivotPhaseEmbed_pivot]
    · simp only [nativeProductExp,actualPivotIndexEquiv_free,hxf,Circle.exp_zero,actualBoundaryPivotPhaseEmbed_nonpivot]
  change literalIntegerTorusMap AG (emb (nativeProductExp x))=_
  rw [hl,literalIntegerTorusMap_exp]
  funext l
  rw [actualBookResidualParameterExp_value]
  change Circle.exp (∑j : S.indices,(AG j l : ℝ)*lift j)=_
  congr 1
  classical
  letI : Fintype NN := Fintype.ofFinite _
  rw [←(E).sum_comp (fun j↦(AG j l : ℝ)*lift j),Fintype.sum_sum_type]
  simp only [h0x,mul_zero,Finset.sum_const_zero,add_zero,actualPivotIndexEquiv_pivot]
  have h := congrArg ((RG).coord l) ((RB).sum_repr v)
  rw [map_sum] at h
  simp only [map_smul,smul_eq_mul] at h
  rw [←h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hxp,actualBoundaryPivotMarking_column Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B]
  dsimp only [x]
  simp only [Basis.coord_apply]
  ring
end CannasHarness.Chapter29ActualBoundaryPivotEquivariant
