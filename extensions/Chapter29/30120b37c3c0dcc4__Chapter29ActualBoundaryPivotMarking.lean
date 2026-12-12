import CannasHarness.Chapter29ActualBoundaryPivotQuotientChart
import CannasHarness.Chapter29OriginalResidualTorusAction
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29ActualBoundaryPivotMarking
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter28PivotKernelTorusHomeomorph
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalFullTorusQuotientAction
open CannasHarness.Chapter29OriginalResidualTorusAction
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29NativePivotPhaseSmoothness
open CannasHarness.Chapter29ActualBoundaryPivotData
open CannasHarness.Chapter29ActualBoundaryPivotOpenSlice
open CannasHarness.Chapter29ActualBoundaryPivotQuotientChart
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
local notation "TD" => S.indices→Circle
local notation "TR" => Fin n→Circle
local notation "HT" => CircleProductModel S.indices
local notation "HR" => CircleProductModel (Fin n)
local notation "pr0" => actualResidualTorusProjection Gamma normal bounds P S hCompact q hq hPrim hCharts
local notation "sec0" => actualResidualTorusSection Gamma normal bounds P S hCompact q hq hPrim hCharts
local notation "A" => actualSelectedNormalCoordinates Gamma normal B.pivot.basis S.indices

/-- Local independent pivot rotations are literal original ambient
phases, with precisely one on all nonpivot coordinates. -/
def actualBoundaryPivotPhaseEmbed : TR→*TD where
  toFun t j := Sum.elim t (fun _ : NN↦1) ((E).symm j)
  map_one' := by
    funext j; obtain ⟨k|c,rfl⟩ := (E).surjective j <;> simp
  map_mul' t u := by
    funext j; obtain ⟨k|c,rfl⟩ := (E).surjective j <;> simp
local notation "emb" => actualBoundaryPivotPhaseEmbed Gamma normal bounds P S B

omit [FiniteDimensional ℝ D] in
theorem actualBoundaryPivotPhaseEmbed_pivot (t : TR) (k : Fin n) : emb t (B.pivot.index k)=t k := by
  rw [←actualPivotIndexEquiv_pivot B.pivot.index k]
  simp [actualBoundaryPivotPhaseEmbed]

omit [FiniteDimensional ℝ D] in
theorem actualBoundaryPivotPhaseEmbed_nonpivot (t : TR) (i : NN) : emb t i.val=1 := by
  rw [←actualPivotIndexEquiv_free B.pivot.index i]
  simp [actualBoundaryPivotPhaseEmbed]

/-- Actual monomial quotient in the new local integral pivot basis. -/
def actualBoundaryPivotTorusProjection : TD→*TR := literalIntegerTorusMap A
local notation "pr" => actualBoundaryPivotTorusProjection Gamma normal bounds P S B

omit [FiniteDimensional ℝ D] in
theorem actualBoundaryPivotTorusProjection_embed (t : TR) : pr (emb t)=t := by
  classical
  letI : Fintype NN := Fintype.ofFinite _
  funext k
  change literalIntegerTorusMap A (emb t) k=t k
  rw [pivotTorusMap_factor A E (actualBoundaryPivot_matrix_value Gamma normal bounds P S B)]
  simp only [actualPivotIndexEquiv_pivot,actualPivotIndexEquiv_free,actualBoundaryPivotPhaseEmbed_pivot,
    actualBoundaryPivotPhaseEmbed_nonpivot,one_zpow,Finset.prod_const_one,mul_one]

omit [FiniteDimensional ℝ D] in
theorem actualBoundaryPivotTorusProjection_kernel :
    (pr).ker=(literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker :=
  actual_kernel_basis_independent_any_index Gamma normal S.indices B.pivot.basis Z0

private theorem equal_value_of_shared_kernel {G H K : Type*} [Group G] [Group H] [Group K]
    (a : G→*H) (b : G→*K) (h : a.ker=b.ker) (x y : G) (he : b x=b y) : a x=a y := by
  have hm : x/y∈b.ker := by
    change b (x/y)=1
    rw [map_div,he,div_self']
  rw [←h] at hm
  change a (x/y)=1 at hm
  exact div_eq_one.mp ((map_div a x y).symm.trans hm)

theorem actualBoundaryPivotTorusProjection_same_kernel : (pr).ker=(pr0).ker :=
  actual_kernel_basis_independent_any_index Gamma normal S.indices B.pivot.basis
    (actualOriginalNormalPivotData Gamma normal bounds P S hCompact q hq hPrim hCharts).basis

/-- The actual native residual torus marking, not an identification of
different pivot bases by notation. Both maps are literal integer
monomials composed with literal phase embeddings. -/
def actualBoundaryPivotResidualMarking : TR≃*TR where
  toFun t := pr0 (emb t)
  invFun t := pr (sec0 t)
  map_mul' x y := ((pr0).comp emb).map_mul x y
  left_inv t := calc
    pr (sec0 (pr0 (emb t)))=pr (emb t) := equal_value_of_shared_kernel pr pr0
      (actualBoundaryPivotTorusProjection_same_kernel Gamma normal bounds P S hCompact q hq hPrim hCharts B) _ _
      (actualResidualTorusProjection_section Gamma normal bounds P S hCompact q hq hPrim hCharts (pr0 (emb t)))
    _=t := actualBoundaryPivotTorusProjection_embed Gamma normal bounds P S B t
  right_inv t := calc
    pr0 (emb (pr (sec0 t)))=pr0 (sec0 t) := equal_value_of_shared_kernel pr0 pr
      (actualBoundaryPivotTorusProjection_same_kernel Gamma normal bounds P S hCompact q hq hPrim hCharts B).symm _ _
      (actualBoundaryPivotTorusProjection_embed Gamma normal bounds P S B (pr (sec0 t)))
    _=t := actualResidualTorusProjection_section Gamma normal bounds P S hCompact q hq hPrim hCharts t
local notation "mark" => actualBoundaryPivotResidualMarking Gamma normal bounds P S hCompact q hq hPrim hCharts B

omit [FiniteDimensional ℝ D] in
theorem actualBoundaryPivotPhaseEmbed_contMDiff :
    letI := standardCircleProductChartedSpace (Fin n)
    letI := standardCircleProductChartedSpace S.indices
    ContMDiff 𝓘(ℝ,HR) 𝓘(ℝ,HT) ∞ emb := by
  letI := standardCircleProductChartedSpace (Fin n)
  letI := standardCircleProductChartedSpace S.indices
  apply standardCircleProduct_contMDiff_of_coords S.indices
  intro j
  obtain ⟨k|i,rfl⟩ := (E).surjective j
  · simpa only [actualPivotIndexEquiv_pivot,actualBoundaryPivotPhaseEmbed_pivot] using
      standardCircleProduct_eval_contMDiff (Fin n) k
  · simpa only [actualPivotIndexEquiv_free,actualBoundaryPivotPhaseEmbed_nonpivot] using
      (contMDiff_const (I:=𝓘(ℝ,HR)) (I':=𝓡 1) (c:=(1:Circle)))

omit [FiniteDimensional ℝ D] in
theorem actualBoundaryPivotTorusProjection_contMDiff :
    letI := standardCircleProductChartedSpace S.indices
    letI := standardCircleProductChartedSpace (Fin n)
    ContMDiff 𝓘(ℝ,HT) 𝓘(ℝ,HR) ∞ pr := by
  letI := standardCircleProductChartedSpace S.indices
  letI := standardCircleProductChartedSpace (Fin n)
  apply standardCircleProduct_contMDiff_of_coords (Fin n)
  intro k
  exact nativeCircleProduct_monomial_contMDiff S.indices (fun i↦A i k)

theorem actualBoundaryPivotResidualMarking_contMDiff :
    letI := standardCircleProductChartedSpace (Fin n)
    ContMDiff 𝓘(ℝ,HR) 𝓘(ℝ,HR) ∞ mark := by
  letI := standardCircleProductChartedSpace (Fin n)
  letI := standardCircleProductChartedSpace S.indices
  exact (actualResidualTorusProjection_contMDiff Gamma normal bounds P S hCompact q hq hPrim hCharts).comp
    (actualBoundaryPivotPhaseEmbed_contMDiff Gamma normal bounds P S B)

theorem actualBoundaryPivotResidualMarking_inverse_contMDiff :
    letI := standardCircleProductChartedSpace (Fin n)
    ContMDiff 𝓘(ℝ,HR) 𝓘(ℝ,HR) ∞ (mark).symm := by
  letI := standardCircleProductChartedSpace (Fin n)
  letI := standardCircleProductChartedSpace S.indices
  exact (actualBoundaryPivotTorusProjection_contMDiff Gamma normal bounds P S B).comp
    (actualResidualTorusSection_contMDiff Gamma normal bounds P S hCompact q hq hPrim hCharts)

def actualBoundaryPivotResidualTopologicalMarking : TR≃ₜ*TR := by
  letI := standardCircleProductChartedSpace (Fin n)
  exact ⟨mark,(actualBoundaryPivotResidualMarking_contMDiff Gamma normal bounds P S hCompact q hq hPrim hCharts B).continuous,
    (actualBoundaryPivotResidualMarking_inverse_contMDiff Gamma normal bounds P S hCompact q hq hPrim hCharts B).continuous⟩
end CannasHarness.Chapter29ActualBoundaryPivotMarking
