import CannasHarness.Chapter28NativeCyclicWeightedAverage
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeCyclicInvariantFixedWindow
open CannasHarness.Chapter28NativeCyclicWeightedAverage
open CannasHarness.Chapter28NativeFiniteInvolutionAverage

section Window
variable {M : Type*}

/-- The actual finite intersection of all power-preimages of a
given open window for the same cyclic map. -/
def nativeCyclicWindowCore (f : M → M) (m : ℕ) (U : Set M) : Set M :=
  {q | ∀ j ∈ Finset.range m, (f^[j]) q ∈ U}

theorem nativeCyclicWindowCore_open [TopologicalSpace M] (f : M → M) (hf : Continuous f)
    (m : ℕ) (U : Set M) (hU : IsOpen U) :
    IsOpen (nativeCyclicWindowCore f m U) := by
  have he : nativeCyclicWindowCore f m U = ⋂ j ∈ Finset.range m, (f^[j]) ⁻¹' U := by
    ext q
    simp only [nativeCyclicWindowCore,mem_setOf_eq,mem_iInter,mem_preimage]
  rw [he]
  exact isOpen_biInter_finset (fun i _ ↦ hU.preimage (hf.iterate i))

theorem nativeCyclicWindowCore_subset (f : M → M) (m : ℕ) (hm : 0 < m) (U : Set M) :
    nativeCyclicWindowCore f m U ⊆ U :=
  fun _ h ↦ h 0 (Finset.mem_range.mpr hm)

theorem nativeCyclicWindowCore_invariant (f : M → M) (m : ℕ) (hm : 0 < m) (hfm : f^[m] = id)
    (U : Set M) : MapsTo f (nativeCyclicWindowCore f m U) (nativeCyclicWindowCore f m U) := by
  intro q hq j hj
  have hj' : j < m := Finset.mem_range.mp hj
  change (f^[j]) (f q) ∈ U
  rw [← Function.iterate_succ_apply]
  by_cases hs : j+1 < m
  · exact hq _ (Finset.mem_range.mpr hs)
  · have he : j.succ=m := Nat.le_antisymm (Nat.succ_le_of_lt hj') (Nat.le_of_not_gt hs)
    rw [he,hfm,id_eq]
    exact nativeCyclicWindowCore_subset f m hm U hq

end Window

section Native
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "I" => 𝓘(ℝ,E)

structure ActualCyclicFixedWindow (f : M → M) (m : ℕ) (p : M) where
  chart : OpenPartialHomeomorph M E
  center_mem : p ∈ chart.source
  center_zero : chart p = 0
  center_inverse : chart.symm 0 = p
  invariant_source : MapsTo f chart.source chart.source
  weighted_coordinates : ∀ q ∈ chart.source, chart q = nativeCyclicWeightedAverage f m p q
  entwines : ∀ q ∈ chart.source, chart (f q) = nativeCyclicJet f p (chart q)
  chart_smoothAt_center : ContMDiffAt I I ∞ chart p
  inverse_smoothAt_center : ContMDiffAt I I ∞ chart.symm 0
  chart_jet : HasMFDerivAt I I chart p (ContinuousLinearMap.id ℝ E)
  inverse_jet : HasMFDerivAt I I chart.symm 0 (ContinuousLinearMap.id ℝ E)

theorem actualCyclicFixedWindow_iff (f : M → M) (m : ℕ) (p : M)
    (W : ActualCyclicFixedWindow (E:=E) f m p) {q : M} (hq : q ∈ W.chart.source) :
    f q = q ↔ nativeCyclicJet f p (W.chart q) = W.chart q := by
  rw [← W.entwines q hq]
  exact ⟨congrArg W.chart, fun h ↦ W.chart.injOn (W.invariant_source hq) hq h⟩

theorem actualCyclicFixedWindow_inverse_iff (f : M → M) (m : ℕ) (p : M)
    (W : ActualCyclicFixedWindow (E:=E) f m p) {v : E} (hv : v ∈ W.chart.target) :
    f (W.chart.symm v) = W.chart.symm v ↔ nativeCyclicJet f p v = v := by
  have he := actualCyclicFixedWindow_iff f m p W (W.chart.map_target hv)
  rw [W.chart.right_inv hv] at he
  exact he

/-- The actual model window is invariant under the actual native jet. -/
theorem actualCyclicFixedWindow_target_invariant (f : M → M) (m : ℕ) (p : M)
    (W : ActualCyclicFixedWindow (E:=E) f m p) :
    MapsTo (nativeCyclicJet (E:=E) f p) W.chart.target W.chart.target := by
  intro v hv
  let q := W.chart.symm v
  have hq : q ∈ W.chart.source := W.chart.map_target hv
  have hqt := W.chart.map_source (W.invariant_source hq)
  rw [W.entwines q hq] at hqt
  change nativeCyclicJet f p (W.chart (W.chart.symm v)) ∈ W.chart.target at hqt
  rwa [W.chart.right_inv hv] at hqt

/-- The full fixed set in the actual invariant window, as a literal
equality of original chart image and model intersection. -/
theorem actualCyclicFixedWindow_image_fixed_eq (f : M → M) (m : ℕ) (p : M)
    (W : ActualCyclicFixedWindow (E:=E) f m p) :
    W.chart '' (W.chart.source ∩ {q | f q = q}) =
      W.chart.target ∩ {v | nativeCyclicJet (E:=E) f p v = v} := by
  ext v
  constructor
  · rintro ⟨q,⟨hq,hf⟩,rfl⟩
    exact ⟨W.chart.map_source hq,(actualCyclicFixedWindow_iff f m p W hq).mp hf⟩
  · rintro ⟨hv,hA⟩
    exact ⟨W.chart.symm v,⟨W.chart.map_target hv,
      (actualCyclicFixedWindow_inverse_iff f m p W hv).mpr hA⟩,W.chart.right_inv hv⟩

variable [IsManifold (modelWithCornersSelf ℝ E) ∞ M] [CompleteSpace E]

/-- Genuine local conjugacy to the actual (not necessarily
identity) native cyclic jet, on the open core of all powers.
Both maps are native smooth at the indicated center with identity jets. -/
theorem exists_actualCyclicFixedWindow (f : M → M) (hf : ContMDiff I I ∞ f)
    (m : ℕ) (hm : 0 < m) (hfm : f^[m] = id) (p : M) (hp : f p = p) :
    Nonempty (ActualCyclicFixedWindow (E:=E) f m p) := by
  let b := chartAt E p
  let y := b p
  let g := nativeCyclicWeightedAverage (E:=E) f m p
  let F : E → E := g ∘ b.symm
  have hb : p ∈ b.source := mem_chart_source E p
  have hy : y ∈ b.target := b.map_source hb
  have hbyp : b.symm y = p := b.left_inv hb
  have hEx : (⇑(extChartAt I p)) = (b : M → E) := by
    rw [extChartAt_coe]
    rfl
  have hExs : (⇑(extChartAt I p).symm) = (b.symm : E → M) := by
    rw [extChartAt_coe_symm]
    rfl
  have hY : extChartAt I p p = y := congrFun hEx p
  have hFM : (nativeCyclicWeightedModelMap f m p : E → E) = F := by
    unfold nativeCyclicWeightedModelMap
    rw [hExs]
  obtain ⟨hS,hD⟩ := nativeCyclicWeightedModelMap_center_data f hf m hm hfm p hp
  have hFS : ContDiffAt ℝ ∞ F y := by simpa only [hFM,hY] using hS
  have hFD : HasFDerivAt F (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) y := by
    simpa only [hFM,hY,ContinuousLinearEquiv.coe_refl] using hD
  let J := hFS.toOpenPartialHomeomorph F hFD (by simp)
  have hyJ : y ∈ J.source := hFS.mem_toOpenPartialHomeomorph_source hFD (by simp)
  have hF0 : F y = 0 := by
    change g (b.symm y) = 0
    rw [hbyp]
    exact nativeCyclicWeightedAverage_center f m p hp
  have hJ0 : J y = 0 := hF0
  have hJinv : J.symm 0 = y := hJ0 ▸ J.left_inv hyJ
  let e₀ := b.trans J
  have hp₀ : p ∈ e₀.source := ⟨hb,hyJ⟩
  let U := nativeCyclicWindowCore f m e₀.source
  have hU : IsOpen U := nativeCyclicWindowCore_open f hf.continuous m _ e₀.open_source
  have hpU : p ∈ U := by
    intro i _
    rw [Function.iterate_fixed hp i]
    exact hp₀
  have hUs : U ⊆ e₀.source := nativeCyclicWindowCore_subset f m hm e₀.source
  let e := e₀.restrOpen U hU
  have hpE : p ∈ e.source := ⟨hp₀,hpU⟩
  have he₀ : e p=0 := hJ0
  have hInv : MapsTo f e.source e.source := by
    intro q hq
    have hUq : q ∈ U := hq.2
    have hfu : f q ∈ U := nativeCyclicWindowCore_invariant f m hm hfm _ hUq
    exact ⟨hUs hfu,hfu⟩
  have hC (q : M) (hq : q ∈ e.source) : e q = g q := by
    change q ∈ e₀.source ∩ U at hq
    change g (b.symm (b q)) = g q
    rw [b.left_inv hq.1.1]
  have hBS : ContMDiffAt I I ∞ (b : M → E) p :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas («I»:=I) p) hb
  have hBD : HasMFDerivAt I I (b : M → E) p (ContinuousLinearMap.id ℝ E) :=
    nativeFiniteInvolutionChart_jet p
  have hJD : HasMFDerivAt I I (J : E → E) y (ContinuousLinearMap.id ℝ E) :=
    hFD.hasMFDerivAt
  have hInvS : ContDiffAt ℝ ∞ (J.symm : E → E) (F y) := hFS.to_localInverse hFD (by simp)
  have hStrict := hFS.hasStrictFDerivAt' hFD (by simp)
  have hInvD : HasFDerivAt (J.symm : E → E) (ContinuousLinearMap.id ℝ E) (F y) :=
    hStrict.to_localInverse.hasFDerivAt
  have hbInvS : ContMDiffAt I I ∞ (b.symm : E → M) y :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas («I»:=I) p) hy
  have hbInvD : HasMFDerivAt I I (b.symm : E → M) y (ContinuousLinearMap.id ℝ E) := by
    exact (congrArg (fun F' : E → M ↦ HasMFDerivAt I I F' y (ContinuousLinearMap.id ℝ E)) hExs).mp
      (hY ▸ nativeCyclic_preferred_inverse_center_jet (E:=E) p)
  have hCompS : ContMDiffAt I I ∞ e.symm 0 := by
    have hB : ContMDiffAt I I ∞ (b.symm : E → M) (J.symm 0) := hJinv.symm ▸ hbInvS
    exact hB.comp 0 (hF0 ▸ hInvS.contMDiffAt)
  have hCompD : HasMFDerivAt I I e.symm 0 (ContinuousLinearMap.id ℝ E) := by
    have hB : HasMFDerivAt I I b.symm (J.symm 0) (ContinuousLinearMap.id ℝ E) :=
      hJinv.symm ▸ hbInvD
    have hI : HasMFDerivAt I I (J.symm : E → E) 0 (ContinuousLinearMap.id ℝ E) :=
      hF0 ▸ hInvD.hasMFDerivAt
    exact (hB.comp (0:E) hI).congr_mfderiv (ContinuousLinearMap.id_comp _)
  refine ⟨⟨e,hpE,he₀,he₀ ▸ e.left_inv hpE,hInv,hC,?_,?_,hCompS,?_,hCompD⟩⟩
  · intro q hq
    rw [hC _ (hInv hq),hC _ hq]
    exact nativeCyclicWeightedAverage_equivariant f hf m hm hfm p hp q
  · exact hFS.contMDiffAt.comp p hBS
  · exact (hJD.comp p hBD).congr_mfderiv (ContinuousLinearMap.id_comp _)

end Native

#print axioms nativeCyclicWindowCore_open
#print axioms nativeCyclicWindowCore_invariant
#print axioms actualCyclicFixedWindow_iff
#print axioms actualCyclicFixedWindow_inverse_iff
#print axioms actualCyclicFixedWindow_target_invariant
#print axioms actualCyclicFixedWindow_image_fixed_eq
#print axioms exists_actualCyclicFixedWindow
end CannasHarness.Chapter28NativeCyclicInvariantFixedWindow
