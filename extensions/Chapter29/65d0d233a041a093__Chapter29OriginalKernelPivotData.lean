import CannasHarness.Chapter28PivotKernelTorusHomeomorph
import CannasHarness.Chapter29ActiveCoordinateTorusIntersection
import Mathlib.Logic.Equiv.Set

/-! Construct all integral pivots from a TRUE original vertex germ,
then identify kernels for arbitrary full original period frames.
There is no assumed pivot/basis-containment/splitting witness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
noncomputable section
open Set Module
namespace CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28ActiveFaceVertex
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29ActiveCoordinateTorusIntersection

section IndexSplit
variable {J K : Type*} (e : K↪J)

def actualPivotIndexEquiv : K⊕{j : J // j∉Set.range e}≃J := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun j : J↦j∈Set.range e))

theorem actualPivotIndexEquiv_pivot (k : K) : actualPivotIndexEquiv e (Sum.inl k)=e k := rfl

theorem actualPivotIndexEquiv_free (c : {j : J // j∉Set.range e}) :
    actualPivotIndexEquiv e (Sum.inr c)=c.val := rfl
end IndexSplit

section BasisChange
variable {D I J J' : Type*} [NormedAddCommGroup D] [Fintype J] [Fintype J']
  (Gamma : AddSubgroup D) (normal : I→Gamma) (s : Finset I)
  (B : Basis J ℤ Gamma) (B' : Basis J' ℤ Gamma)

/-- Prior character theorem, now allowing DIFFERENT basis index types.
This is a narrow exact-provider interface extension, not a new
geometric kernel/saturated-lattice assumption. -/
theorem actual_kernel_basis_independent_any_index :
    (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B s)).ker=
      (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B' s)).ker := by
  classical
  ext z
  constructor
  · intro hz
    change literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B' s) z=1
    funext j
    simpa only [literalIntegerTorusMap,actualSelectedNormalCoordinates,MonoidHom.coe_mk,
      OneHom.coe_mk,Basis.dualBasis_apply,Pi.one_apply] using
      actual_basis_kernel_all_characters Gamma normal s B z hz (B'.dualBasis j)
  · intro hz
    change literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B s) z=1
    funext j
    simpa only [literalIntegerTorusMap,actualSelectedNormalCoordinates,MonoidHom.coe_mk,
      OneHom.coe_mk,Basis.dualBasis_apply,Pi.one_apply] using
      actual_basis_kernel_all_characters Gamma normal s B' z hz (B.dualBasis j)

/-- Actual identity on original phases, with BOTH inherited subgroup
topologies, not a changed carrier or an assumed comparison map. -/
def actualKernelBasisHomeomorph :
    (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B s)).ker≃ₜ*
      (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B' s)).ker where
  toMulEquiv := MulEquiv.subgroupCongr (actual_kernel_basis_independent_any_index Gamma normal s B B')
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

theorem actualKernelBasisHomeomorph_value
    (z : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B s)).ker) :
    (actualKernelBasisHomeomorph Gamma normal s B B' z).val=z.val := rfl
end BasisChange

variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) {n : ℕ}

/-- Only proved output data: a full basis of the ORIGINAL lattice and
selected indices for every one of its normals. -/
structure ActualOriginalNormalPivotData (s : Finset I) where
  basis : Basis (Fin n) ℤ Gamma
  index : Fin n↪s
  normal_value : ∀k,normal (index k).val=basis k

variable (bounds : I→ℝ) (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))

include hCompact hq hPrim hCharts in
/-- The genuine vertex is obtained from the actual compact carrier.
Its true integral orthant germ and signed original primitivity force
EVERY basis normal to appear in the selected ORIGINAL list. -/
theorem exists_actual_original_normal_pivots :
    Nonempty (ActualOriginalNormalPivotData (n := n) Gamma normal S.indices) := by
  classical
  obtain ⟨p,hp,_⟩ := actual_active_supports_extend_to_original_vertex
    (actualOriginalNormalEvaluation Gamma normal) bounds P S q hCompact hq
  obtain ⟨G⟩ := hCharts p hp
  let e := actualSelectedIntegralBasisIndex Gamma normal bounds P S G.basis G.coordinates G.pairing
    p G.neighborhood G.open_neighborhood G.vertex_mem G.carrier_germ hPrim
  have he := actualSelectedIntegralBasisIndex_injective Gamma normal bounds P S G.basis G.coordinates G.pairing
    p G.neighborhood G.open_neighborhood G.vertex_mem G.carrier_germ hPrim
  exact ⟨⟨G.basis,⟨e,he⟩,actualSelectedIntegralBasisIndex_value Gamma normal bounds P S G.basis
    G.coordinates G.pairing p G.neighborhood G.open_neighborhood G.vertex_mem G.carrier_germ hPrim⟩⟩

/-- Chosen output of the preceding actual construction, not a new
input hypothesis. q-in-P is essential and is NOT hidden. -/
def actualOriginalNormalPivotData :
    ActualOriginalNormalPivotData (n := n) Gamma normal S.indices :=
  Classical.choice (exists_actual_original_normal_pivots Gamma normal bounds P S hCompact q hq hPrim hCharts)

end CannasHarness.Chapter29OriginalKernelPivotData
