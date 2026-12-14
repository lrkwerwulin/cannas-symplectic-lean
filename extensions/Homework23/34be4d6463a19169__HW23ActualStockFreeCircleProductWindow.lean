import CannasHarness.HW23StockFreeCircleOrbitDerivative
import CannasHarness.Chapter30ActualFiniteOrbitProductGerm
import CannasHarness.Chapter30ActualNativeFiniteOrbitWindow

/-! A genuine product window for the original free circle action.
Only the general (not Hamiltonian) verified finite-stabilizer chart
machine is specialized here. Its deck group is proved trivial. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 70000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.HW23
open Smooth.Ch30FiniteStabilizerChart Smooth.Ch30ActualNativeOrbitWindow
open Smooth.Ch30FiniteCoverVolume Smooth.Ch30NativeOpenInverse

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle M]
local notation "SD" => EuclideanSpace ℝ (Fin 1)
local notation "IC" => 𝓘(ℝ,SD)
local notation "IM" => 𝓘(ℝ,E)

/-- Ordinary smooth product chart on the actual saturated open subset
of M. The same phase acts literally by left multiplication. -/
structure ActualStockFreeCircleWindow (p : M) where
  normal : Submodule ℝ E
  normal_finrank : Module.finrank ℝ normal = Module.finrank ℝ E - 1
  base : Opens normal
  outer : Opens base
  slice : Opens outer
  target : Opens M
  origin : slice
  product :
    letI : ChartedSpace normal base := TopologicalSpace.Opens.instChartedSpace (H:=normal) base
    letI : ChartedSpace normal slice := actualNativeTwoOpenLevelsChart (E:=normal) outer slice
    letI : ChartedSpace E target := TopologicalSpace.Opens.instChartedSpace (H:=E) target
    Diffeomorph ((IC).prod 𝓘(ℝ,normal)) IM (Circle×slice) target ∞
  center : (product (1,origin)).val = p
  phase (a g : Circle) (x : slice) : (product (a*g,x)).val = a • (product (g,x)).val

namespace ActualStockFreeCircleWindow
variable {p : M} (W : ActualStockFreeCircleWindow (E:=E) p)

def sliceSection (x : W.slice) : M := (W.product (1,x)).val

theorem image_eq_phaseSection (g : Circle) (x : W.slice) :
    (W.product (g,x)).val = g • W.sliceSection x := by
  simpa only [sliceSection,mul_one] using W.phase g 1 x

theorem target_invariant (g : Circle) (q : M) (hq : q ∈ W.target) :
    g • q ∈ W.target := by
  obtain ⟨⟨a,x⟩,he⟩ := W.product.surjective ⟨q,hq⟩
  have he' : (W.product (a,x)).val = q := congrArg Subtype.val he
  rw [← he',← W.phase g a x]
  exact (W.product (g*a,x)).property

end ActualStockFreeCircleWindow

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

theorem exists_hw23ActualStockFreeCircleWindow
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (p : M)
    (hf : ∀ g : Circle, g • p = p → g = 1) :
    Nonempty (ActualStockFreeCircleWindow (E:=E) p) := by
  let H := MulAction.stabilizer Circle p
  have h1 (a : H) : a = 1 := Subtype.ext (hf a.val a.property)
  letI : Subsingleton H := ⟨fun a b => (h1 a).trans (h1 b).symm⟩
  letI : Fintype H := Fintype.ofFinite H
  letI : ContinuousSMul Circle M := ⟨h.continuous⟩
  obtain ⟨A⟩ := exists_actual_finite_native_transverse_data (G:=Circle) (D:=SD) p h
    (hw23StockCircle_jet_injective_of_free h p hf)
  obtain ⟨C,hC,hCe⟩ := A.exists_actual_native_finite_orbit_product_germ h
  have hp' : ∃ C' : PartialDiffeomorph
      ((IC).prod 𝓘(ℝ,A.normal)) IM (Circle×A.slice) M ∞,
      ((1:Circle),A.origin)∈C'.source ∧ EqOn A.orbitProduct C' C'.source := by
    rw [← modelWithCornersSelf_prod]
    exact ⟨C,hC,hCe⟩
  obtain ⟨B,hB,hBe⟩ := hp'
  let hS (a : H) := hw23StockCircle_element_smooth h (a.val)
  letI aS := A.nativeAction hS
  letI : SMul H A.slice := aS.toSMul
  letI : ContinuousConstSMul H A.slice := ⟨A.actionPoint_continuous⟩
  letI : ProperSpace A.normal := FiniteDimensional.proper ℝ _
  letI : LocallyCompactSpace A.slice := A.slice.2.locallyCompactSpace
  have hStab : H = MulAction.stabilizer Circle (A.inclusion A.origin) := by
    rw [A.inclusion_origin]
  have hmul : ContMDiff ((IC).prod IC) IC ∞ (fun z : Circle×Circle => z.1*z.2) :=
    contMDiff_mul (IC) ∞
  obtain ⟨V,hV,hzV,W,hW,hOpen,hWz,_,hQ,hLocal⟩ :=
    exists_actual_native_finite_slice_orbit_window H A.inclusion A.inclusion_smooth.continuous
      A.origin hStab A.actionPoint_origin A.inclusion_equivariant hmul h B hB hBe
  let J : V → M := A.inclusion ∘ Subtype.val
  let O : Opens M := ⟨actualSliceOrbitImage (G:=Circle) J (W : Set V),hOpen⟩
  letI vAct := actualRestrictedSliceAction H (V : Set A.slice) hV
  letI : SMul H V := vAct.toSMul
  letI := actualFiniteSliceDeckAction H (W : Set V) hW
  letI : ChartedSpace A.normal W := actualNativeTwoOpenLevelsChart (E:=A.normal) V W
  letI : ChartedSpace E O := TopologicalSpace.Opens.instChartedSpace (H:=E) O
  let Q : Circle×W → O := actualSliceOrbitProjection (G:=Circle) J (W : Set V)
  have hQ' : IsQuotientCoveringMap Q H := hQ
  have hInj : Injective Q := by
    intro x y hxy
    obtain ⟨a,ha⟩ := hQ'.apply_eq_iff_mem_orbit.mp hxy
    change a • y = x at ha
    rw [h1 a,one_smul] at ha
    exact ha.symm
  have hSurj : Surjective Q := actualSliceOrbitProjection_surjective J (W : Set V)
  have hl : IsLocalDiffeomorph ((IC).prod 𝓘(ℝ,A.normal)) IM ∞ Q := hLocal
  let F := hl.diffeomorphOfBijective ⟨hInj,hSurj⟩
  let w₀ : W := ⟨⟨A.origin,hzV⟩,hWz⟩
  have hN : Module.finrank ℝ A.normal = Module.finrank ℝ E - 1 := by
    have he := (actualOrbitKernelProductLinearEquiv
      (actualNativeOrbitJet (G:=Circle) (D:=SD) (E:=E) p) A.projection A.left_inverse).toLinearEquiv.finrank_eq
    change Module.finrank ℝ (SD×A.normal) = Module.finrank ℝ E at he
    rw [Module.finrank_prod,finrank_euclideanSpace_fin] at he
    omega
  refine ⟨⟨A.normal,hN,A.slice,V,W,O,w₀,F,?_,?_⟩⟩
  · change (1:Circle) • A.inclusion A.origin = p
    rw [one_smul,A.inclusion_origin]
  · intro a g x
    change (a*g) • J x.val = a • (g • J x.val)
    exact mul_smul a g _

#print axioms ActualStockFreeCircleWindow.image_eq_phaseSection
#print axioms ActualStockFreeCircleWindow.target_invariant
#print axioms exists_hw23ActualStockFreeCircleWindow

end CannasHarness.HW23
