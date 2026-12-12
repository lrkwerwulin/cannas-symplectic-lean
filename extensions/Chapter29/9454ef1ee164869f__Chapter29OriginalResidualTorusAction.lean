import CannasHarness.Chapter29OriginalFullTorusQuotientAction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29OriginalResidualTorusAction
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch25InvariantWedge
open CannasHarness.Smooth.Ch25BasicDescent
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29KernelHamiltonianTensor
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalKernelCompactFreeAction
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalZeroNativeTangents
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalZeroNativeSubmersion
open CannasHarness.Chapter29OriginalQuotientCharacteristic
open CannasHarness.Chapter29ActiveRealNormalKernel
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29ActiveCoordinateTorusIntersection
open CannasHarness.Chapter29OriginalKernelLieCalibration
open CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph
open CannasHarness.Chapter29OriginalComplexStandardForm
open CannasHarness.Chapter29ConstantNativeFormPullback
open CannasHarness.Chapter29OriginalLevelBasicForm
open CannasHarness.Chapter29OriginalKernelJointLevelAction
open CannasHarness.Chapter29PredicateLevelNativeMaps
open CannasHarness.Chapter28PivotKernelTorusHomeomorph
open CannasHarness.Chapter29NativePivotPhaseSmoothness
open CannasHarness.Chapter29OriginalFullTorusQuotientAction
attribute [local instance] actualKernelDualNorm actualKernelDualNormedSpace
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))
local notation "N0" => OriginalNativeKernel Gamma normal Z0 S.indices
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices
local notation "HN" => CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts)
local notation "HZ" => ActualKernelLevelModel Gamma normal S.indices
local notation "HQ" => EuclideanSpace ℝ (Fin (Module.finrank ℝ HZ-Module.finrank ℝ HN))
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "psi" => actualOriginalKernelZeroSmoothAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "hfree" => actualOriginalKernelZeroSmoothAction_free Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "pi0" => actualOriginalZeroQuotientProjection Gamma normal bounds Z0 P S
local notation "CSQ" => actualOriginalZeroQuotientChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts




local notation "G0" => actualOriginalNormalPivotData Gamma normal bounds P S hCompact q hq hPrim hCharts
local notation "C0" => ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts
local notation "eP" => actualPivotIndexEquiv (G0).index
local notation "A0" => actualSelectedNormalCoordinates Gamma normal (G0).basis S.indices
local notation "TD" => S.indices→Circle
local notation "TR" => Fin n→Circle
local notation "HT" => CircleProductModel S.indices
local notation "HR" => CircleProductModel (Fin n)
local notation "act" => actualFullTorusQuotientAction Gamma normal bounds Z0 P S

/-- Literal quotient homomorphism in the genuinely DERIVED integral
period basis. Its kernel will be identified with the SAME original N. -/
def actualResidualTorusProjection : TD→*TR := literalIntegerTorusMap A0
local notation "prT" => actualResidualTorusProjection Gamma normal bounds P S hCompact q hq hPrim hCharts

/-- Actual global integral torus section: pivot phases are the inputs,
all nonpivots are1. The pivots were proved from original geometry. -/
def actualResidualTorusSection : TR→*TD where
  toFun t j := Sum.elim t (fun _ : C0↦1) ((eP).symm j)
  map_one' := by
    funext j
    obtain ⟨k|c,rfl⟩ := (eP).surjective j <;> simp
  map_mul' t u := by
    funext j
    obtain ⟨k|c,rfl⟩ := (eP).surjective j <;> simp
local notation "secT" => actualResidualTorusSection Gamma normal bounds P S hCompact q hq hPrim hCharts

theorem actualResidualTorusSection_pivot (t : TR) (k : Fin n) :
    secT t ((G0).index k)=t k := by
  change Sum.elim t (fun _ : C0↦1) ((eP).symm ((eP) (Sum.inl k)))=t k
  rw [Equiv.symm_apply_apply]
  rfl

theorem actualResidualTorusSection_free (t : TR) (c : C0) : secT t c.val=1 := by
  change Sum.elim t (fun _ : C0↦1) ((eP).symm ((eP) (Sum.inr c)))=1
  rw [Equiv.symm_apply_apply]
  rfl

theorem actualResidualTorusPivotCoordinates (k l : Fin n) :
    A0 ((eP) (Sum.inl k)) l=if k=l then 1 else 0 := by
  rw [actualPivotIndexEquiv_pivot]
  change (G0).basis.repr (normal ((G0).index k).val) l=_
  rw [(G0).normal_value]
  simp [Basis.repr_self,Finsupp.single_apply]

/-- Native section is a RIGHT inverse of the actual torus map. -/
theorem actualResidualTorusProjection_section (t : TR) : prT (secT t)=t := by
  funext k
  change literalIntegerTorusMap A0 (secT t) k=t k
  rw [pivotTorusMap_factor A0 (eP)
    (actualResidualTorusPivotCoordinates Gamma normal bounds P S hCompact q hq hPrim hCharts)]
  rw [actualPivotIndexEquiv_pivot,actualResidualTorusSection_pivot]
  have hf : (∏c : C0,secT t ((eP) (Sum.inr c))^(A0 ((eP) (Sum.inr c)) k))=1 := by
    simp only [actualPivotIndexEquiv_free,actualResidualTorusSection_free,one_zpow,Finset.prod_const_one]
  rw [hf,mul_one]

/-- The group quotient is genuinely by the ORIGINAL full monomial
kernel, not by a new identity component or an assumed kernel model. -/
theorem actualResidualTorusProjection_kernel :
    (prT).ker=(literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker :=
  actual_kernel_basis_independent_any_index Gamma normal S.indices (G0).basis Z0

/-- Native C-infinity section, with STOCK source and target product
Circle atlases; no smooth character/splitting assumption. -/
theorem actualResidualTorusSection_contMDiff :
    letI := standardCircleProductChartedSpace (Fin n)
    letI := standardCircleProductChartedSpace S.indices
    ContMDiff 𝓘(ℝ,HR) 𝓘(ℝ,HT) ∞ secT := by
  letI := standardCircleProductChartedSpace (Fin n)
  letI := standardCircleProductChartedSpace S.indices
  apply standardCircleProduct_contMDiff_of_coords S.indices
  intro j
  obtain ⟨k|c,rfl⟩ := (eP).surjective j
  · simpa only [actualPivotIndexEquiv_pivot,actualResidualTorusSection_pivot] using
      standardCircleProduct_eval_contMDiff (Fin n) k
  · simpa only [actualPivotIndexEquiv_free,actualResidualTorusSection_free] using
      (contMDiff_const (I := 𝓘(ℝ,HR)) (I' := 𝓡 1) (c := (1 : Circle)))

/-- Genuine smoothness of the original quotient homomorphism. -/
theorem actualResidualTorusProjection_contMDiff :
    letI := standardCircleProductChartedSpace S.indices
    letI := standardCircleProductChartedSpace (Fin n)
    ContMDiff 𝓘(ℝ,HT) 𝓘(ℝ,HR) ∞ prT := by
  letI := standardCircleProductChartedSpace S.indices
  letI := standardCircleProductChartedSpace (Fin n)
  apply standardCircleProduct_contMDiff_of_coords (Fin n)
  intro k
  exact nativeCircleProduct_monomial_contMDiff S.indices (fun i↦A0 i k)

/-- Actual residual torus action, defined on the IDENTICAL old Q. -/
def actualResidualTorusAction (t : TR) (b : Q0) : Q0 := act (secT t) b
local notation "resAct" => actualResidualTorusAction Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts

/-- FULL factorization: every original Td element acts exactly by
its image in Td/N. Not merely a chosen residual subgroup action. -/
theorem actualResidualTorusAction_factor (g : TD) (b : Q0) : act g b=resAct (prT g) b := by
  let h : TD := g/(secT (prT g))
  have hh : h∈(literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker := by
    rw [←actualResidualTorusProjection_kernel Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts]
    change prT (g/(secT (prT g)))=1
    rw [map_div,actualResidualTorusProjection_section,div_self']
  let a : N0 := ⟨h,hh⟩
  have hm : h*secT (prT g)=g := div_mul_cancel g _
  calc
    act g b=act (h*secT (prT g)) b := congrArg (fun u : TD↦act u b) hm.symm
    _ = act h (act (secT (prT g)) b) := actualFullTorusQuotientAction_mul Gamma normal bounds Z0 P S _ _ _
    _ = resAct (prT g) b := actualFullTorusQuotientAction_kernel Gamma normal bounds Z0 P S a _


/-- Exact invariance of the actual descended D*-valued moment under
EVERY original coordinate phase, hence under the genuine residual torus. -/
theorem actualOriginalResidualMoment_fullAction (g : TD) (b : Q0) :
    CannasHarness.Chapter29OriginalResidualMoment.actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts (act g b)=
    CannasHarness.Chapter29OriginalResidualMoment.actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts b := by
  induction b using Quotient.inductionOn with
  | h z => exact CannasHarness.Chapter29OriginalResidualMoment.actualResidualAmbientMoment_rotation Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts g z.val

/-- Native JOINT smooth residual action with original quotient atlas. -/
def actualResidualTorusSmoothAction :
    letI := CSN
    letI := standardCircleProductChartedSpace (Fin n)
    letI := (B0).chartedSpace
    letI := CSQ
    SmoothAction HR TR HQ Q0 := by
  letI := CSN
  letI := standardCircleProductChartedSpace (Fin n)
  letI := standardCircleProductChartedSpace S.indices
  letI := (B0).chartedSpace
  letI := CSQ
  refine {
    action := resAct
    one := ?_
    mul := ?_
    smooth := ?_ }
  · intro b
    change act (secT 1) b=b
    rw [map_one]
    exact actualFullTorusQuotientAction_one Gamma normal bounds Z0 P S b
  · intro t u b
    change act (secT (t*u)) b=act (secT t) (act (secT u) b)
    rw [map_mul]
    exact actualFullTorusQuotientAction_mul Gamma normal bounds Z0 P S _ _ _
  · exact (actualFullTorusQuotientAction_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).comp
      (((actualResidualTorusSection_contMDiff Gamma normal bounds P S hCompact q hq hPrim hCharts).comp contMDiff_fst).prodMk contMDiff_snd)

end CannasHarness.Chapter29OriginalResidualTorusAction
