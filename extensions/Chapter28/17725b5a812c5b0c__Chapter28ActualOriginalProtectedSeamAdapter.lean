import CannasHarness.Chapter28ActualNativeProtectedSeams
import CannasHarness.Chapter28ActualNativeSupportedPhysicalGauge

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualOriginalProtectedSeamAdapter
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualPhysicalGaugeAnchorLift
open CannasHarness.Chapter28ActualNativePhysicalSymplecticGauge
open CannasHarness.Chapter28ActualNativeSupportedPhysicalGauge
open CannasHarness.Chapter28ActualNativeTargetSupportedComposition
open CannasHarness.Chapter28ActualNativeProtectedSeams

variable {N E F M P:Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P]
local notation "D" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (D→L[ℝ]ℝ)
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N


/-- The earlier actual native support package supplies the finite
attachment data, with the identical physical support and map. -/
def actualNativeTargetSupportOfPhysicalGauge
    (φ:SmoothAction D G F P) (ζ:SymplecticForm F P) (ν:P→V)
    {P₀ Q W:Set V} {f:V→ℝ} {C:G} {q:V}
    (B:ActualNativeSupportedPhysicalGauge φ ζ ν P₀ Q W f C q univ) :
    ActualNativeTargetSupportedGauge φ.action ν ζ.form := by
  have hS := B.checked.source_eq
  have hT := B.checked.target_eq
  refine ⟨B.gauge,tsupport B.cutoff,⟨isOpen_univ,by rw [hS,preimage_univ],by rw [hT,preimage_univ],?_,?_,?_,?_⟩,
    B.support_compact,fun y hy↦B.stationary y (mem_univ _) hy⟩
  · intro g y _
    exact ⟨hS.symm ▸ mem_univ _,(B.checked.equivariant g y (mem_univ _)).2⟩
  · intro g y _
    exact hT.symm ▸ mem_univ _
  · exact fun y _↦B.checked.moment y (mem_univ _)
  · exact fun y _↦B.checked.symplectic y (mem_univ _)

def actualNativeMarkedSeamOfPhysicalGauge
    (φ:SmoothAction D G F P) (ζ:SymplecticForm F P) (ν:P→V)
    {a:G→M→M} {μ:M→V} {Ω:Form E M 2}
    (A:ActualNativeComparisonAtlas (E:=E) (F:=F) (M:=M) (P:=P) ℕ a φ.action μ ν Ω ζ.form) (i j:ℕ) (hij:i<j)
    {P₀ Q W:Set V} {f:V→ℝ} {C:G} {q:V}
    (B:ActualNativeSupportedPhysicalGauge φ ζ ν P₀ Q W f C q univ)
    (hB:EqOn B.gauge (A.transition i j) (ν ⁻¹' B.plateau)) : ActualNativeMarkedSeam A j := by
  refine ⟨i,hij,actualNativeTargetSupportOfPhysicalGauge φ ζ ν B,B.plateau,?_,fun _ hy↦hB hy.1⟩
  intro v hv
  have hv1 : B.cutoff v=1 := B.cutoff_one hv
  have hv' : v∈Function.support B.cutoff := by
    change B.cutoff v≠0
    rw [hv1]
    exact one_ne_zero
  exact subset_tsupport B.cutoff hv'

/-- A point of the already genuine plateau outside a protected
closed physical region admits an actual smaller supported seam
which avoids that region. The old localized scalar is reused;
the old anchor phase is already inside it. This is a pointwise
separation result, not a simultaneous decomposition of all seams. -/
theorem exists_actualNativeMarkedSeam_avoid_protected
    (φ:SmoothAction D G F P) (ζ:SymplecticForm F P) (ν:P→V)
    {a:G→M→M} {μ:M→V} {Ω:Form E M 2}
    (A:ActualNativeComparisonAtlas (E:=E) (F:=F) (M:=M) (P:=P) ℕ a φ.action μ ν Ω ζ.form) {i j:ℕ} (hij:i<j)
    (hφ:φ.IsSymplectic ζ) (hν:IsMomentMap φ ζ ν)
    (hConv:Convex ℝ (range ν)) (hInt:(interior (range ν)).Nonempty)
    {Q W:Set V} {f:V→ℝ} {C:G} {q:V}
    (B:ActualNativeSupportedPhysicalGauge φ ζ ν (range ν) Q W f C q univ)
    (hB:EqOn B.gauge (A.transition i j) (ν ⁻¹' B.plateau))
    (K:Set V) (hK:IsClosed K) (v:V) (hv:v∈B.plateau) (hvk:v∉K) :
    ∃L:ActualNativeMarkedSeam A j, L.parent=i ∧ v∈L.plateau ∧ L.plateau⊆B.plateau ∧
      Disjoint L.patch.physicalSupport K ∧ EqOn L.patch.gauge B.gauge (ν ⁻¹' L.plateau) := by
  let F₀ := fun z↦B.cutoff z*actualPhysicalGaugeAbsorbedScalar f q C z
  let O := B.plateau∩Kᶜ
  have hO : IsOpen O := B.plateau_open.inter hK.isOpen_compl
  obtain ⟨D₀⟩ := exists_actualNativeSupportedPhysicalGauge φ ζ ν hφ hν (range ν) (range ν) O hConv hInt
    (uniqueDiffOn_convex hConv hInt) hO inter_subset_left F₀ B.scalar_smooth 1 v ⟨hv,hvk⟩
    univ isOpen_univ (fun _ _ _↦mem_univ _) (fun y _↦mem_range_self y)
  have hEq : EqOn D₀.gauge B.gauge (ν ⁻¹' D₀.plateau) := fun y hy↦
    (D₀.agrees_on_plateau y (mem_univ _) hy).trans (congrFun B.checked.forward y).symm
  have hComp : EqOn D₀.gauge (A.transition i j) (ν ⁻¹' D₀.plateau) := fun _ hy↦
    (hEq hy).trans (hB (D₀.plateau_inside hy).1)
  let L := actualNativeMarkedSeamOfPhysicalGauge φ ζ ν A i j hij D₀ hComp
  refine ⟨L,rfl,D₀.center_mem,fun _ hy↦(D₀.plateau_inside hy).1,?_,hEq⟩
  exact Set.disjoint_left.mpr (fun _ hy hk↦(D₀.support_inside hy).2 hk)

#print axioms actualNativeMarkedSeamOfPhysicalGauge
#print axioms exists_actualNativeMarkedSeam_avoid_protected
end CannasHarness.Chapter28ActualOriginalProtectedSeamAdapter
