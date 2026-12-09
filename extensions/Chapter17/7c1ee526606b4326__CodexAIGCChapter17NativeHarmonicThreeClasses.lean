import CannasHarness.CodexAIGCChapter17NativeThreeHodgeDirectSums
import CannasHarness.CodexAIGCChapter17NativeHodgeFrameIndependence

/-! The genuine closed/exact real degree-three quotient, its harmonic
class map, and the star comparison with actual degree-one harmonics.
Compact adjointness kills closed coexact three-forms. The resulting
surjectivity criterion explicitly distinguishes the remaining analytic
global degree-three decomposition. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Module MeasureTheory
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch17NativeHarmonicThreeClasses

open Ch17FlatTwoGaffney Ch17EuclideanStokes Ch17TopFormLinearity
  Ch17HodgeOverlap Ch17HodgeCovector Ch17ManifoldHodgeLaplacian Ch17VariableHodgeStar
  Ch17NativeCompactStokes Ch17HodgePositivity Ch17IntegratedAdjoint Ch30CartanPrincipal
  Ch17NativeHarmonicOneFinite Ch17NativeDeRhamOneFinite Ch17HarmonicCharacterization
  Ch17NativeHodgeFrameIndependence Ch17KahlerSurfaceAlgebra

private abbrev literalModuleQuotient {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (P : Submodule R V) := V ⧸ P

section Classes

variable (M : Type*) [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold 𝓘(ℝ,K) ∞ M]

/-- The actual smooth degree-three cocycles. -/
def nativeClosedThree : Submodule ℝ (Form K M 3) where
  carrier := {A | A.IsSmooth ∧ A.exteriorDerivative = 0}
  zero_mem' := ⟨(smoothFormSubmodule (E := K) (M := M) 3).zero_mem,
    by simpa only [zero_smul] using nativeExteriorDerivative_smul (0:ℝ) (0 : Form K M 3)⟩
  add_mem' := by
    rintro A B ⟨hA,hdA⟩ ⟨hB,hdB⟩
    exact ⟨(smoothFormSubmodule (E := K) (M := M) 3).add_mem hA hB,
      by rw [nativeExteriorDerivative_add A B hA hB,hdA,hdB,add_zero]⟩
  smul_mem' := by
    rintro r A ⟨hA,hdA⟩
    exact ⟨(smoothFormSubmodule (E := K) (M := M) 3).smul_mem r hA,
      by rw [nativeExteriorDerivative_smul,hdA,smul_zero]⟩

variable {M}

theorem mem_nativeClosedThree (A : Form K M 3) :
    A ∈ nativeClosedThree M ↔ A.IsSmooth ∧ A.exteriorDerivative = 0 := Iff.rfl

/-- Genuine smooth exterior differential in degree two with its literal
closed degree-three target, using the proved native d²=0. -/
def nativeDTwoIntoClosedThree : SmoothForms (E := K) (M := M) 2 →ₗ[ℝ] nativeClosedThree M where
  toFun B := ⟨B.val.exteriorDerivative,realExteriorDerivative_isSmooth B.val B.property,
    nativeExteriorDerivative_squared B.val B.property⟩
  map_add' A B := Subtype.ext (nativeExteriorDerivative_add A.val B.val A.property B.property)
  map_smul' r A := Subtype.ext (nativeExteriorDerivative_smul r A.val)

/-- Degree-three boundaries are a literal image, not a symbolic quotient
by an externally supplied exactness predicate. -/
def nativeExactThreeInClosed (M : Type*) [TopologicalSpace M] [ChartedSpace K M]
    [IsManifold 𝓘(ℝ,K) ∞ M] : Submodule ℝ (nativeClosedThree M) :=
  LinearMap.range (nativeDTwoIntoClosedThree (M := M))

theorem mem_nativeExactThreeInClosed (A : nativeClosedThree M) :
    A ∈ nativeExactThreeInClosed M ↔ ∃ B : Form K M 2, B.IsSmooth ∧ B.exteriorDerivative = A.val := by
  constructor
  · rintro ⟨B,hB⟩
    exact ⟨B.val,B.property,congrArg Subtype.val hB⟩
  · rintro ⟨B,hBs,hB⟩
    exact ⟨⟨B,hBs⟩,Subtype.ext hB⟩

/-- Actual smooth real degree-three de Rham cohomology. -/
abbrev NativeSmoothDeRhamThree (M : Type*) [TopologicalSpace M] [ChartedSpace K M]
    [IsManifold 𝓘(ℝ,K) ∞ M] :=
  literalModuleQuotient (R := ℝ) (V := ↥(nativeClosedThree M)) (nativeExactThreeInClosed M)

def nativeDeRhamThreeClass : nativeClosedThree M →ₗ[ℝ] NativeSmoothDeRhamThree M where
  toFun A := Quotient.mk'' A
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem nativeClosedThree_neg_mem (E : Submodule ℝ (nativeClosedThree M))
    (A : nativeClosedThree M) (h : A ∈ E) : -A ∈ E := by
  have hn : (-1 : ℝ) • A ∈ E := E.smul_mem (-1) h
  have he : (-1 : ℝ) • A = -A := by
    apply Subtype.ext
    funext p
    exact neg_one_smul ℝ (show AlternatingFiber K 3 from A.val p)
  exact he ▸ hn

private theorem threeQuotientRel_iff_sub (P : Submodule ℝ (nativeClosedThree M))
    (A B : nativeClosedThree M) : P.quotientRel A B ↔ A - B ∈ P := by
  unfold Submodule.quotientRel
  rw [QuotientAddGroup.leftRel_apply]
  constructor
  · intro h
    have hn : -(-A+B) ∈ P := nativeClosedThree_neg_mem P (-A+B) h
    have he : -(-A+B) = A-B := by
      apply Subtype.ext
      change -(-A.val+B.val) = A.val-B.val
      abel
    exact he ▸ hn
  · intro h
    have hn : -(A-B) ∈ P := nativeClosedThree_neg_mem P (A-B) h
    have he : -(A-B) = -A+B := by
      apply Subtype.ext
      change -(A.val-B.val) = -A.val+B.val
      abel
    exact he ▸ hn

theorem nativeDeRhamThreeClass_eq_zero_iff (A : nativeClosedThree M) :
    nativeDeRhamThreeClass A = 0 ↔ A ∈ nativeExactThreeInClosed M := by
  let E := nativeExactThreeInClosed M
  change (Quotient.mk'' A : NativeSmoothDeRhamThree M) = Quotient.mk'' (0 : nativeClosedThree M) ↔ A ∈ E
  have h0 : A - (0 : nativeClosedThree M) = A := by
    apply Subtype.ext
    funext p
    exact sub_zero (show AlternatingFiber K 3 from A.val p)
  constructor
  · intro h
    have hh : E.quotientRel A (0 : nativeClosedThree M) := Quotient.exact h
    have hn := (threeQuotientRel_iff_sub E A 0).mp hh
    exact h0 ▸ hn
  · intro h
    have hn : A - (0 : nativeClosedThree M) ∈ E := h0.symm ▸ h
    exact Quotient.sound ((threeQuotientRel_iff_sub E A 0).mpr hn)

omit [IsManifold 𝓘(ℝ,K) ∞ M] in
private theorem nativeThree_smoothOn_univ_iff {k : ℕ} (A : Form K M k) :
    A.IsSmoothOn univ ↔ A.IsSmooth := by
  simp [Form.IsSmoothOn,Form.IsSmooth]

/-- No new cocycles are introduced by the project's existing span-based
definition on the whole manifold. -/
theorem nativeClosedThree_eq_project_cocycles :
    nativeClosedThree M = deRhamCocycles K M (univ : Set M) 3 := by
  unfold deRhamCocycles
  have hS : {A : Form K M 3 | A.IsSmoothOn univ ∧ ∀ p ∈ (univ : Set M),
      A.exteriorDerivative p = 0} = (nativeClosedThree M : Set (Form K M 3)) := by
    ext A
    simp only [mem_setOf_eq,SetLike.mem_coe,mem_nativeClosedThree,nativeThree_smoothOn_univ_iff,mem_univ,
      forall_const]
    exact and_congr_right fun _ => funext_iff.symm
  rw [hS,Submodule.span_eq]

def nativeExactThreeAmbient (M : Type*) [TopologicalSpace M] [ChartedSpace K M]
    [IsManifold 𝓘(ℝ,K) ∞ M] : Submodule ℝ (Form K M 3) :=
  (nativeExactThreeInClosed M).map (nativeClosedThree M).subtype

theorem mem_nativeExactThreeAmbient (A : Form K M 3) :
    A ∈ nativeExactThreeAmbient M ↔ ∃ B : Form K M 2, B.IsSmooth ∧ B.exteriorDerivative = A := by
  constructor
  · rintro ⟨C,hC,hCA⟩
    obtain ⟨B,hB,hd⟩ := (mem_nativeExactThreeInClosed C).mp hC
    exact ⟨B,hB,hd.trans hCA⟩
  · rintro ⟨B,hBs,hd⟩
    let C : nativeClosedThree M := nativeDTwoIntoClosedThree ⟨B,hBs⟩
    exact ⟨C,⟨⟨B,hBs⟩,rfl⟩,hd⟩

theorem nativeExactThreeAmbient_eq_project_boundaries :
    nativeExactThreeAmbient M = deRhamBoundaries K M (univ : Set M) 3 := by
  change nativeExactThreeAmbient M =
    Submodule.span ℝ {A : Form K M 3 | ∃ B : Form K M 2, B.IsSmoothOn univ ∧
      ∀ p ∈ (univ : Set M), A p = B.exteriorDerivative p}
  have hS : {A : Form K M 3 | ∃ B : Form K M 2, B.IsSmoothOn univ ∧
      ∀ p ∈ (univ : Set M), A p = B.exteriorDerivative p} =
      (nativeExactThreeAmbient M : Set (Form K M 3)) := by
    ext A
    simp only [mem_setOf_eq,SetLike.mem_coe,mem_nativeExactThreeAmbient,nativeThree_smoothOn_univ_iff,mem_univ,
      forall_const]
    exact exists_congr fun B => and_congr_right fun _ => funext_iff.symm.trans eq_comm
  rw [hS,Submodule.span_eq]

/-- The actual closed/exact quotient equals the project's existing real
global degree-three cohomology, not just an untracked choice of model. -/
def nativeSmoothDeRhamThree_equiv_project :
    NativeSmoothDeRhamThree M ≃ₗ[ℝ] DeRhamCohomology K M (univ : Set M) 3 := by
  change NativeSmoothDeRhamThree M ≃ₗ[ℝ]
    cohomologyQuotient (deRhamCocycles K M univ 3) (deRhamBoundaries K M univ 3)
  rw [← nativeClosedThree_eq_project_cocycles,← nativeExactThreeAmbient_eq_project_boundaries]
  have h : nativeExactThreeInClosed M = (nativeExactThreeAmbient M).comap (nativeClosedThree M).subtype := by
    ext A
    exact (mem_nativeExactThreeInClosed A).trans (mem_nativeExactThreeAmbient A.val).symm
  exact Submodule.quotEquivOfEq _ _ h

end Classes

section Harmonic

variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold 𝓘(ℝ,K) ∞ M]

local notation "D" => Form.exteriorDerivative
local notation "δ₁" => fun b g => manifoldMetricCodifferential b (k:=0) (by decide : 1≤4) g
local notation "δ₃" => fun b g => manifoldMetricCodifferential b (k:=2) (by decide : 3≤4) g
local notation "δ₄" => fun b g => manifoldMetricCodifferential b (k:=3) (by decide : 4≤4) g

variable (b : Basis (Fin 4) ℝ K) (g : RiemannianMetric K M)
  (ha : PositiveAtlas b M) (hg : MetricCoefficientsSmooth b g)

local notation "S₁" => nativeOneAuxStarLinear b (rfl : 1+3=4) g
local notation "S₃" => nativeOneAuxStarLinear b (rfl : 3+1=4) g

include ha

private theorem star31_star13 (A : Form K M 1) : S₃ (S₁ A) = -A := by
  change manifoldHodgeStar b (rfl : 3+1=4) g
    (manifoldHodgeStar b (rfl : 1+3=4) g A) = -A
  exact (manifoldHodgeStar_square b ha (rfl : 1+3=4) g A).trans (by
    rw [show (-1 : ℝ)^((1:ℕ)*3) = -1 by norm_num]; exact neg_one_smul ℝ A)

private theorem star13_star31 (A : Form K M 3) : S₁ (S₃ A) = -A := by
  change manifoldHodgeStar b (rfl : 1+3=4) g
    (manifoldHodgeStar b (rfl : 3+1=4) g A) = -A
  exact (manifoldHodgeStar_square b ha (rfl : 3+1=4) g A).trans (by
    rw [show (-1 : ℝ)^((3:ℕ)*1) = -1 by norm_num]; exact neg_one_smul ℝ A)

/-- The actual manifold Hodge star from one-forms to three-forms.
The true inverse is negative star in degree three. -/
def nativeStarOneThreeAmbient : Form K M 1 ≃ₗ[ℝ] Form K M 3 :=
  LinearEquiv.ofBijective S₁ (by
    constructor
    · intro A B h
      have hS := congrArg S₃ h
      rw [star31_star13 b g ha,star31_star13 b g ha] at hS
      exact neg_injective hS
    · intro A
      refine ⟨-S₃ A,?_⟩
      rw [map_neg,star13_star31 b g ha,neg_neg])

include hg

/-- A smooth closed and coclosed real one-form gives a smooth closed
and coclosed real three-form by the actual signed star identities. -/
theorem nativeStarOne_closed_coclosed (A : Form K M 1)
    (hA : A.IsSmooth) (hd : D A = 0) (hδ : δ₁ b g A = 0) :
    (S₁ A).IsSmooth ∧ D (S₁ A) = 0 ∧ δ₃ b g (S₁ A) = 0 := by
  refine ⟨manifoldHodgeStar_isSmooth b ha (rfl : 1+3=4) g hg A hA,?_,?_⟩
  · have h := manifoldD_star b g ha (k:=0) (l:=3) (rfl : 1+3=4) A
    change D (S₁ A) = ((-1 : ℝ)^(0+1)) •
      nativeOneAuxStarLinear b (rfl : 0+4=4) g (δ₁ b g A) at h
    rw [hδ,map_zero,smul_zero] at h
    exact h
  · have h := manifoldCodifferential_star b g ha (k:=1) (l:=2) (rfl : 1+(2+1)=4) A
    change δ₃ b g (S₁ A) = ((-1 : ℝ)^(1+1)) •
      nativeOneAuxStarLinear b (rfl : 2+2=4) g (D A) at h
    rw [hd,map_zero,smul_zero] at h
    exact h

/-- The converse on actual closed and coclosed smooth three-forms. -/
theorem nativeStarThree_closed_coclosed (A : Form K M 3)
    (hA : A.IsSmooth) (hd : D A = 0) (hδ : δ₃ b g A = 0) :
    (S₃ A).IsSmooth ∧ D (S₃ A) = 0 ∧ δ₁ b g (S₃ A) = 0 := by
  refine ⟨manifoldHodgeStar_isSmooth b ha (rfl : 3+1=4) g hg A hA,?_,?_⟩
  · have h := manifoldD_star b g ha (k:=2) (l:=1) (rfl : 3+1=4) A
    change D (S₃ A) = ((-1 : ℝ)^(2+1)) •
      nativeOneAuxStarLinear b (rfl : 2+2=4) g (δ₃ b g A) at h
    rw [hδ,map_zero,smul_zero] at h
    exact h
  · have h := manifoldCodifferential_star b g ha (k:=3) (l:=0) (rfl : 3+(0+1)=4) A
    change δ₁ b g (S₃ A) = ((-1 : ℝ)^(3+1)) •
      nativeOneAuxStarLinear b (rfl : 4+0=4) g (D A) at h
    rw [hd,map_zero,smul_zero] at h
    exact h

/-- The native genuine smooth degree-three harmonic subspace. Its
literal closed/coclosed characterization is proved immediately below. -/
def nativeHarmonicThreeSubmodule : Submodule ℝ (Form K M 3) :=
  (nativeHarmonicOneSubmodule b g ha hg).map (nativeStarOneThreeAmbient b g ha).toLinearMap

theorem mem_nativeHarmonicThreeSubmodule (A : Form K M 3) :
    A ∈ nativeHarmonicThreeSubmodule b g ha hg ↔
      A.IsSmooth ∧ D A = 0 ∧ δ₃ b g A = 0 := by
  rw [nativeHarmonicThreeSubmodule,Submodule.mem_map]
  constructor
  · rintro ⟨B,hB,hBA⟩
    have hm := (mem_nativeHarmonicOneSubmodule b g ha hg B).mp hB
    change S₁ B = A at hBA
    exact hBA ▸ nativeStarOne_closed_coclosed b g ha hg B hm.1 hm.2.1 hm.2.2
  · rintro ⟨hA,hd,hδ⟩
    have hm : S₃ A ∈ nativeHarmonicOneSubmodule b g ha hg :=
      (mem_nativeHarmonicOneSubmodule b g ha hg _).mpr
        (nativeStarThree_closed_coclosed b g ha hg A hA hd hδ)
    refine ⟨-S₃ A,(nativeHarmonicOneSubmodule b g ha hg).neg_mem hm,?_⟩
    change S₁ (-S₃ A) = A
    rw [map_neg,star13_star31 b g ha,neg_neg]

/-- Actual real linear Hodge-star equivalence on the two literal
closed/coclosed subspaces in degrees one and three. -/
def nativeHarmonicOneThreeStarEquiv :
    nativeHarmonicOneSubmodule b g ha hg ≃ₗ[ℝ] nativeHarmonicThreeSubmodule b g ha hg :=
  (nativeStarOneThreeAmbient b g ha).submoduleMap _

theorem nativeHarmonicThreeSubmodule_change_frame (c : Basis (Fin 4) ℝ K)
    (hc : PositiveAtlas c M) (gc : MetricCoefficientsSmooth c g) :
    nativeHarmonicThreeSubmodule c g hc gc = nativeHarmonicThreeSubmodule b g ha hg := by
  ext A
  rw [mem_nativeHarmonicThreeSubmodule,mem_nativeHarmonicThreeSubmodule]
  change (A.IsSmooth ∧ D A = 0 ∧ manifoldMetricCodifferential c (by decide : 3≤4) g A = 0) ↔ _
  rw [manifoldMetricCodifferential_change_frame b c]

/-- Inclusion of genuine smooth harmonic forms into genuine closed forms. -/
def nativeHarmonicThreeClosedInclusion :
    nativeHarmonicThreeSubmodule b g ha hg →ₗ[ℝ] nativeClosedThree M where
  toFun A := ⟨A.val,((mem_nativeHarmonicThreeSubmodule b g ha hg A.val).mp A.property).1,
    ((mem_nativeHarmonicThreeSubmodule b g ha hg A.val).mp A.property).2.1⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- The actual native harmonic class map for third real de Rham cohomology. -/
def nativeHarmonicThreeClass :
    nativeHarmonicThreeSubmodule b g ha hg →ₗ[ℝ] NativeSmoothDeRhamThree M :=
  nativeDeRhamThreeClass.comp (nativeHarmonicThreeClosedInclusion b g ha hg)

variable [T2Space M] [CompactSpace M]

/-- The degree-three literal compact Hodge Laplacian kernel is exactly
the native smooth closed/coclosed intersection just constructed. -/
theorem mem_nativeSmoothLaplaceThreeKernel (A : Form K M 3) :
    A ∈ nativeHarmonicThreeSubmodule b g ha hg ↔
      A.IsSmooth ∧ manifoldHodgeLaplacian b g 3 (by decide : 3≤4) A = 0 := by
  let c := l2Frame 3
  have hc : PositiveAtlas c M := (positiveAtlas_change_frame b c).mp ha
  have hgc := metricCoefficientsSmooth_change_frame b c g hg
  rw [mem_nativeHarmonicThreeSubmodule]
  change (A.IsSmooth ∧ D A = 0 ∧ manifoldMetricCodifferential b (by decide : 3≤4) g A = 0) ↔ _
  rw [manifoldHodgeLaplacian_change_frame c b,manifoldMetricCodifferential_change_frame c b]
  exact ⟨fun ⟨hs,hd,hδ⟩ => ⟨hs,(laplacian_eq_zero_iff_closed_coclosed g hc hgc
    (by decide : 3≤3+1) A hs).mpr ⟨hd,hδ⟩⟩,
    fun ⟨hs,hΔ⟩ => ⟨hs,(laplacian_eq_zero_iff_closed_coclosed g hc hgc
      (by decide : 3≤3+1) A hs).mp hΔ⟩⟩

/-- Finite dimensionality of the actual smooth compact harmonic kernel
in degree three, transported through one/three star. -/
theorem nativeHarmonicThree_finiteDimensional :
    FiniteDimensional ℝ (nativeHarmonicThreeSubmodule b g ha hg) := by
  letI : FiniteDimensional ℝ (nativeHarmonicOneSubmodule b g ha hg) :=
    nativeHarmonicOne_finiteDimensional b g ha hg
  exact Module.Finite.equiv (nativeHarmonicOneThreeStarEquiv b g ha hg)

/-- Actual compact adjoint positivity gives injectivity of the real
degree-three harmonic class map; no surjectivity is assumed. -/
theorem nativeHarmonicThreeClass_injective : Function.Injective (nativeHarmonicThreeClass b g ha hg) := by
  let H := nativeHarmonicThreeSubmodule b g ha hg
  let L := nativeHarmonicThreeClass b g ha hg
  have hz (A : H) (hA : L A = 0) : A = 0 := by
    have hA' : nativeDeRhamThreeClass (nativeHarmonicThreeClosedInclusion b g ha hg A) = 0 := hA
    have hE := (nativeDeRhamThreeClass_eq_zero_iff
      (nativeHarmonicThreeClosedInclusion b g ha hg A)).mp hA'
    obtain ⟨B,hBs,hd⟩ := (mem_nativeExactThreeInClosed _).mp hE
    have hr : D B = A.val := hd
    have hm := (mem_nativeHarmonicThreeSubmodule b g ha hg A.val).mp A.property
    apply Subtype.ext
    exact nativeCompact_exact_coclosed_eq_zero (k:=2) (l:=1)
      b ha (rfl : 2+(1+1)=4) g hg A.val B hm.1 hBs hr hm.2.2
  intro A B hab
  have hab' : L A = L B := hab
  have hSub : L (A-B) = L A - L B := map_sub L A B
  exact sub_eq_zero.mp (hz (A-B) (hSub.trans (sub_eq_zero.mpr hab')))

/-- The genuinely closed part of the native degree-three coexact image
vanishes. This uses actual integration, not a splitting assumption. -/
theorem nativeClosedCoexactThree_eq_zero (A : Form K M 3) (U : Form K M 4)
    (hA : A.IsSmooth) (hU : U.IsSmooth) (hd : D A = 0)
    (hδ : δ₄ b g U = A) : A = 0 := by
  have h := nativeCompactHodgePairing_adjoint (k:=3) (l:=0)
    b ha (rfl : 3+(0+1)=4) g hg A U hA hU
  change compactHodgePairing volume b (rfl : 4+0=4) g (D A) U =
    compactHodgePairing volume b (rfl : 3+1=4) g A (δ₄ b g U) at h
  rw [hd,hδ,compactHodgePairing_symm volume b ha (rfl : 4+0=4) g 0 U,
    nativeCompactHodgePairing_zero_right b ha] at h
  by_contra hne
  exact (ne_of_gt (compactHodgePairing_self_pos volume b ha (rfl : 3+1=4) g hg A hA hne)) h.symm

/-- Exactly the needed extraction: a *closed* form with the genuine
smooth Hodge decomposition has zero coexact part and gives the class
of its harmonic summand. -/
theorem nativeThreeHarmonicRepresentative_of_literal_split (A : nativeClosedThree M)
    (H : nativeHarmonicThreeSubmodule b g ha hg)
    (B : SmoothForms (E:=K) (M:=M) 2) (U : SmoothForms (E:=K) (M:=M) 4)
    (hSplit : A.val = H.val + D B.val + δ₄ b g U.val) :
    nativeHarmonicThreeClass b g ha hg H = nativeDeRhamThreeClass A := by
  let C := δ₄ b g U.val
  have hH := (mem_nativeHarmonicThreeSubmodule b g ha hg H.val).mp H.property
  have hB := realExteriorDerivative_isSmooth B.val B.property
  have hHB : (H.val + D B.val).IsSmooth :=
    (smoothFormSubmodule (E:=K) (M:=M) 3).add_mem hH.1 hB
  have hC : C.IsSmooth :=
    manifoldMetricCodifferential_isSmooth b ha (by decide : 4≤4) g hg U.val U.property
  have hDHB : D (H.val + D B.val) = 0 := by
    rw [nativeExteriorDerivative_add _ _ hH.1 hB,hH.2.1,
      nativeExteriorDerivative_squared B.val B.property,add_zero]
  have hdc := congrArg (fun V : Form K M 3 => D V) hSplit
  change D A.val = D (H.val + D B.val + C) at hdc
  rw [A.property.2,nativeExteriorDerivative_add _ _ hHB hC,hDHB,zero_add] at hdc
  have hc := nativeClosedCoexactThree_eq_zero b g ha hg C U.val hC U.property hdc.symm rfl
  have hA : A = nativeHarmonicThreeClosedInclusion b g ha hg H + nativeDTwoIntoClosedThree B := by
    apply Subtype.ext
    change A.val = H.val + D B.val
    change A.val = H.val + D B.val + C at hSplit
    rw [hc,add_zero] at hSplit
    exact hSplit
  have hE : nativeDeRhamThreeClass (nativeDTwoIntoClosedThree B) = 0 :=
    (nativeDeRhamThreeClass_eq_zero_iff _).mpr ⟨B,rfl⟩
  change nativeDeRhamThreeClass (nativeHarmonicThreeClosedInclusion b g ha hg H) = _
  rw [hA,map_add,hE,add_zero]

/-- On every closed three-form, genuine smooth Hodge splitting supplies
the entire harmonic class comparison, since its coexact term vanishes. -/
theorem nativeHarmonicThreeClass_surjective_of_literal_splits
    (hSplit : ∀ A : nativeClosedThree M,
      ∃ (H : nativeHarmonicThreeSubmodule b g ha hg)
        (B : SmoothForms (E:=K) (M:=M) 2) (U : SmoothForms (E:=K) (M:=M) 4),
        A.val = H.val + D B.val + δ₄ b g U.val) :
    Function.Surjective (nativeHarmonicThreeClass b g ha hg) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro A
  obtain ⟨H,B,U,h⟩ := hSplit A
  exact ⟨H,nativeThreeHarmonicRepresentative_of_literal_split b g ha hg A H B U h⟩

end Harmonic

section RecoveredHodgeSplitting

open Ch17PrincipalSymbol Ch17ScalarHodge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold 𝓘(ℝ,K) ∞ M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]

local notation "D" => Form.exteriorDerivative
local notation "δ₄" => fun b g => manifoldMetricCodifferential b (k:=3) (by decide : 4≤4) g

variable (b : Basis (Fin 4) ℝ K) (g : RiemannianMetric K M)
  (ha : PositiveAtlas b M) (hg : MetricCoefficientsSmooth b g)

/-- The replayed literal smooth three-form Hodge decomposition,
translated without replacing the cohomological carrier or changing the
reference basis in the statement. All three summands use the old exact
analytic proof, the actual operators, and the same smooth manifold. -/
theorem nativeThree_literal_hodge_splitting (A : SmoothForms (E:=K) (M:=M) 3) :
    ∃ (H : nativeHarmonicThreeSubmodule b g ha hg)
      (B : SmoothForms (E:=K) (M:=M) 2) (U : SmoothForms (E:=K) (M:=M) 4),
      A.val = H.val + D B.val + δ₄ b g U.val := by
  let c := l2Frame 3
  have hc : PositiveAtlas c M := (positiveAtlas_change_frame b c).mp ha
  have hgc := metricCoefficientsSmooth_change_frame b c g hg
  obtain ⟨x,hx,_⟩ := nativeSmoothThree_existsUnique_hodgeComponents g hc hgc A
  have hΔ : nativeSmoothThreeLaplace g hc hgc x.1.val = 0 :=
    (nativeSmoothHarmonicThree_mem_iff g hc hgc x.1.val).mp x.1.property
  have hΔc : manifoldHodgeLaplacian c g 3 (by decide : 3≤4) x.1.val.val = 0 :=
    congrArg (fun W : SmoothForms (E:=K) (M:=M) 3 => W.val) hΔ
  have hΔb : manifoldHodgeLaplacian b g 3 (by decide : 3≤4) x.1.val.val = 0 := by
    rw [manifoldHodgeLaplacian_change_frame c b]
    exact hΔc
  let H : nativeHarmonicThreeSubmodule b g ha hg :=
    ⟨x.1.val.val,(mem_nativeSmoothLaplaceThreeKernel b g ha hg x.1.val.val).mpr ⟨x.1.val.property,hΔb⟩⟩
  obtain ⟨B,hB⟩ := (nativeSmoothExactThree_mem_iff g hc hgc x.2.1.val).mp x.2.1.property
  obtain ⟨U,hU⟩ := (nativeSmoothCoexactThree_mem_iff g hc hgc x.2.2.val).mp x.2.2.property
  have hD : D B.val = x.2.1.val.val :=
    congrArg (fun W : SmoothForms (E:=K) (M:=M) 3 => W.val) hB
  have hδc : δ₄ c g U.val = x.2.2.val.val :=
    congrArg (fun W : SmoothForms (E:=K) (M:=M) 3 => W.val) hU
  have hδb : δ₄ b g U.val = x.2.2.val.val := by
    change manifoldMetricCodifferential b (by decide : 4≤4) g U.val = _
    rw [manifoldMetricCodifferential_change_frame c b]
    exact hδc
  have hh : H.val + (x.2.1.val.val + x.2.2.val.val) = A.val :=
    congrArg (fun W : SmoothForms (E:=K) (M:=M) 3 => W.val) hx
  refine ⟨H,B,U,?_⟩
  rw [hD,hδb,add_assoc]
  exact hh.symm

/-- Every genuine degree-three de Rham class has an actual harmonic
representative, from the recovered smooth Hodge decomposition and the
native compact adjoint proof excluding a closed coexact remainder. -/
theorem nativeHarmonicThreeClass_surjective :
    Function.Surjective (nativeHarmonicThreeClass b g ha hg) := by
  apply nativeHarmonicThreeClass_surjective_of_literal_splits b g ha hg
  intro A
  exact nativeThree_literal_hodge_splitting b g ha hg ⟨A.val,A.property.1⟩

/-- The class map itself, on actual harmonic three-forms. -/
def nativeHarmonicThreeDeRhamEquiv :
    nativeHarmonicThreeSubmodule b g ha hg ≃ₗ[ℝ] NativeSmoothDeRhamThree M :=
  LinearEquiv.ofBijective (nativeHarmonicThreeClass b g ha hg)
    ⟨nativeHarmonicThreeClass_injective b g ha hg,nativeHarmonicThreeClass_surjective b g ha hg⟩

def nativeHarmonicThreeProjectDeRhamEquiv :
    nativeHarmonicThreeSubmodule b g ha hg ≃ₗ[ℝ] DeRhamCohomology K M (univ : Set M) 3 :=
  (nativeHarmonicThreeDeRhamEquiv b g ha hg).trans nativeSmoothDeRhamThree_equiv_project

include b g ha hg in
theorem nativeProjectDeRhamThree_finiteDimensional :
    FiniteDimensional ℝ (DeRhamCohomology K M (univ : Set M) 3) := by
  letI : FiniteDimensional ℝ (nativeHarmonicThreeSubmodule b g ha hg) :=
    nativeHarmonicThree_finiteDimensional b g ha hg
  exact Module.Finite.equiv (nativeHarmonicThreeProjectDeRhamEquiv b g ha hg)

variable [ConnectedSpace M]

/-- The explicit cohomological realization of the genuine Hodge star
via unique harmonic representatives, not star on arbitrary closed forms. -/
def nativeProjectDeRhamOneThreeEquiv :
    DeRhamCohomology K M (univ : Set M) 1 ≃ₗ[ℝ] DeRhamCohomology K M (univ : Set M) 3 :=
  ((nativeArbitraryFrameHarmonicOneDeRhamEquiv b g ha hg).trans
    nativeSmoothDeRhamOne_equiv_project).symm.trans
    ((nativeHarmonicOneThreeStarEquiv b g ha hg).trans (nativeHarmonicThreeProjectDeRhamEquiv b g ha hg))

include b g ha hg in
theorem nativeProjectDeRhamOneThree_finrank_eq :
    Module.finrank ℝ (DeRhamCohomology K M (univ : Set M) 1) =
      Module.finrank ℝ (DeRhamCohomology K M (univ : Set M) 3) :=
  (nativeProjectDeRhamOneThreeEquiv b g ha hg).finrank_eq

include b ha in
/-- Both odd real de Rham dimensions on the compact connected Kähler
surface are even. The fixed atlas has positive chart transitions;
no additional witness of symplectic orientation is required. -/
theorem nativeKahler_odd_projectDeRham_finrank_even
    (w : SymplecticForm K M) (G : SmoothRiemannianMetric K M)
    (J : AlmostComplexStructure K M) (hJ : J.IsIntegrable) (hG : IsCompatibleTriple w G J) :
    Even (Module.finrank ℝ (DeRhamCohomology K M (univ : Set M) 1)) ∧
      Even (Module.finrank ℝ (DeRhamCohomology K M (univ : Set M) 3)) := by
  have h₁ := nativePositiveAtlasKahler_projectDeRhamOne_even_finrank b ha w G J hJ hG
  have hgc := kahler_metricCoefficientsSmooth_of_compatible b w G J hG
  exact ⟨h₁,(nativeProjectDeRhamOneThree_finrank_eq b G.metric ha hgc) ▸ h₁⟩

include b ha in
/-- All odd real de Rham degrees at most four, in the stated Kähler scope. -/
theorem nativeKahler_all_odd_projectDeRham_finrank_even
    (w : SymplecticForm K M) (G : SmoothRiemannianMetric K M)
    (J : AlmostComplexStructure K M) (hJ : J.IsIntegrable) (hG : IsCompatibleTriple w G J)
    {q : ℕ} (hq : q ≤ 4) (hodd : Odd q) :
    Even (Module.finrank ℝ (DeRhamCohomology K M (univ : Set M) q)) := by
  obtain ⟨m,hm⟩ := hodd
  have hq' : q = 1 ∨ q = 3 := by omega
  have h := nativeKahler_odd_projectDeRham_finrank_even b ha w G J hJ hG
  rcases hq' with rfl | rfl
  · exact h.1
  · exact h.2

end RecoveredHodgeSplitting

end CannasHarness.Smooth.Ch17NativeHarmonicThreeClasses
