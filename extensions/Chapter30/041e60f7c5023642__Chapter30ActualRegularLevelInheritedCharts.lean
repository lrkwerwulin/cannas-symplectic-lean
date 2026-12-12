import CannasHarness.Chapter30ActualSmoothNativeMomentProjection
import CannasHarness.Chapter27FixedOpenCharts

/-! Actual regular levels with the inherited topology, a common model
of the true dimension difference, and explicit forward/inverse charts. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold Module
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch27FixedAtlas

variable {E F M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

/-- The physical moment preimage with its existing subspace topology. -/
abbrev ActualNativeRegularLevel (f : M→F) (a : F) := {p : M // f p=a}

/-- The manifold model selected from the exact finite-dimensional rank. -/
abbrev ActualNativeRegularLevelModel (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  EuclideanSpace ℝ (Fin (finrank ℝ E-finrank ℝ F))

local notation "Kmod" => ActualNativeRegularLevelModel E F

abbrev nativeRegularLevelDerivative (f : M→F) (p : M) : E→L[ℝ]F := mfderiv IE IF f p
abbrev nativeRegularLevelKernel (f : M→F) (p : M) :=
  LinearMap.ker (nativeRegularLevelDerivative (E:=E) f p).toLinearMap

def actualRegularLevelModelEquiv (f : M→F) (p : M)
    (hr : Surjective (nativeRegularLevelDerivative (E:=E) f p)) :
    Kmod ≃L[ℝ] nativeRegularLevelKernel (E:=E) f p := by
  let D := nativeRegularLevelDerivative (E:=E) f p
  have hD : LinearMap.range D.toLinearMap=⊤ := LinearMap.range_eq_top.mpr hr
  have h := D.toLinearMap.finrank_range_add_finrank_ker
  rw [hD,finrank_top] at h
  apply ContinuousLinearEquiv.ofFinrankEq
  rw [finrank_euclideanSpace_fin]
  change finrank ℝ E-finrank ℝ F=finrank ℝ (LinearMap.ker D.toLinearMap)
  omega

structure ActualRegularLevelProjection (f : M→F) (p : M) where
  ambient : OpenPartialHomeomorph M (F×nativeRegularLevelKernel (E:=E) f p)
  memSource : p∈ambient.source
  zero : ambient p=(0,0)
  smooth : ContMDiffOn IE 𝓘(ℝ,F×nativeRegularLevelKernel (E:=E) f p) ∞ ambient ambient.source
  smoothInverse : ContMDiffOn 𝓘(ℝ,F×nativeRegularLevelKernel (E:=E) f p) IE ∞ ambient.symm ambient.target
  clock : ∀ q∈ambient.source, f q=f p+(ambient q).1

def actualRegularLevelProjection (f : M→F) (hf : ContMDiff IE IF ∞ f) (p : M)
    (hr : Surjective (nativeRegularLevelDerivative (E:=E) f p)) : ActualRegularLevelProjection (E:=E) f p := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact Classical.choice (show Nonempty (ActualRegularLevelProjection (E:=E) f p) from by
    obtain ⟨e,hs,h0,he,hei,hf⟩ := actual_smooth_native_moment_projection f hf p hr
    exact ⟨⟨e,hs,h0,he,hei,hf⟩⟩)

variable (f : M→F) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) (∞ : ℕ∞ω) f) (a : F)
variable (hr : ∀ p : ActualNativeRegularLevel f a, Surjective (nativeRegularLevelDerivative (E:=E) f p))

def levelAmbient (p : ActualNativeRegularLevel f a) :
    ActualRegularLevelProjection (E:=E) f p.val :=
  actualRegularLevelProjection (E:=E) f hf p.val (hr p)

def actualLevelCoordinateInsert (p : ActualNativeRegularLevel f a) :
    Kmod →L[ℝ] F×nativeRegularLevelKernel (E:=E) f p :=
  (0 : Kmod→L[ℝ]F).prod (actualRegularLevelModelEquiv (E:=E) f p (hr p)).toContinuousLinearMap

omit [FiniteDimensional ℝ F] [IsManifold IE ∞ M] in
theorem actualLevelCoordinateInsert_apply (p : ActualNativeRegularLevel f a) (y : Kmod) :
    actualLevelCoordinateInsert (E:=E) f a hr p y=(0,actualRegularLevelModelEquiv (E:=E) f p (hr p) y) := rfl

abbrev actualLevelChartSource (p : ActualNativeRegularLevel f a) : Set (ActualNativeRegularLevel f a) :=
  Subtype.val ⁻¹' (levelAmbient (E:=E) f hf a hr p).ambient.source

abbrev actualLevelChartTarget (p : ActualNativeRegularLevel f a) : Set Kmod :=
  actualLevelCoordinateInsert (E:=E) f a hr p ⁻¹' (levelAmbient (E:=E) f hf a hr p).ambient.target

theorem actual_level_first_coordinate_zero (p q : ActualNativeRegularLevel f a)
    (hq : q∈actualLevelChartSource (E:=E) f hf a hr p) :
    ((levelAmbient (E:=E) f hf a hr p).ambient q).1=0 := by
  have h := (levelAmbient (E:=E) f hf a hr p).clock q hq
  rw [q.2,p.2] at h
  exact add_left_cancel (h.symm.trans (add_zero a).symm)

def actualLevelChartHomeomorph (p : ActualNativeRegularLevel f a) :
    actualLevelChartSource (E:=E) f hf a hr p ≃ₜ actualLevelChartTarget (E:=E) f hf a hr p := by
  let A := levelAmbient (E:=E) f hf a hr p
  let e := A.ambient
  let L := actualRegularLevelModelEquiv (E:=E) f p (hr p)
  let J := actualLevelCoordinateInsert (E:=E) f a hr p
  let U := actualLevelChartSource (E:=E) f hf a hr p
  let V := actualLevelChartTarget (E:=E) f hf a hr p
  have hFwd (q : U) : J (L.symm (e q.1).2)=e q.1 := by
    change (0,L (L.symm (e q.1).2))=e q.1
    exact Prod.ext (actual_level_first_coordinate_zero (E:=E) f hf a hr p q.1 q.2).symm
      (L.apply_symm_apply (e q.1).2)
  have hBack (y : V) : f (e.symm (J y.1))=a := by
    have h := A.clock (e.symm (J y.1)) (e.map_target y.2)
    change f (e.symm (J y.1))=f p+(e (e.symm (J y.1))).1 at h
    rw [e.right_inv y.2,p.2,actualLevelCoordinateInsert_apply] at h
    exact h.trans (add_zero a)
  let forward : U→V := fun q => ⟨L.symm (e q.1).2,by
    change J (L.symm (e q.1).2)∈e.target
    rw [hFwd q]
    exact e.map_source q.2⟩
  let inverse : V→U := fun y =>
    ⟨⟨e.symm (J y.1),hBack y⟩,e.map_target y.2⟩
  refine ⟨⟨forward,inverse,?_,?_⟩,?_,?_⟩
  · intro q
    apply Subtype.ext
    apply Subtype.ext
    change e.symm (J (L.symm (e q.1).2))=(q.1:M)
    rw [hFwd q,e.left_inv q.2]
  · intro y
    apply Subtype.ext
    change L.symm (e (e.symm (J y.1))).2=(y:Kmod)
    rw [e.right_inv y.2,actualLevelCoordinateInsert_apply]
    exact L.symm_apply_apply y.1
  · let α : U→e.source := fun q => ⟨q.1.1,q.2⟩
    have hα : Continuous α := by fun_prop
    have hc : Continuous (fun q : U => L.symm (e q.1).2) :=
      L.symm.continuous.comp ((e.continuousOn.restrict.comp hα).snd)
    exact hc.subtype_mk (fun q => (forward q).2)
  · let γ : V→e.target := fun y => ⟨J y.1,y.2⟩
    have hγ : Continuous γ := by fun_prop
    have hc : Continuous (fun y : V => e.symm (J y.1)) :=
      e.continuousOn_symm.restrict.comp hγ
    exact (hc.subtype_mk hBack).subtype_mk (fun y => (inverse y).2)

def actualNativeRegularLevelChart (p : ActualNativeRegularLevel f a) :
    OpenPartialHomeomorph (ActualNativeRegularLevel f a) Kmod :=
  chartFromOpenHomeomorph (actualLevelChartSource (E:=E) f hf a hr p) (actualLevelChartTarget (E:=E) f hf a hr p)
    ((levelAmbient (E:=E) f hf a hr p).ambient.open_source.preimage continuous_subtype_val)
    ((levelAmbient (E:=E) f hf a hr p).ambient.open_target.preimage (actualLevelCoordinateInsert (E:=E) f a hr p).continuous)
    (actualLevelChartHomeomorph (E:=E) f hf a hr p) ⟨p,(levelAmbient (E:=E) f hf a hr p).memSource⟩

theorem actualNativeRegularLevelChart_source (p : ActualNativeRegularLevel f a) :
    (actualNativeRegularLevelChart (E:=E) f hf a hr p).source=actualLevelChartSource (E:=E) f hf a hr p :=
  chartFromOpenHomeomorph_source _ _ _ _ _ _

theorem actualNativeRegularLevelChart_target (p : ActualNativeRegularLevel f a) :
    (actualNativeRegularLevelChart (E:=E) f hf a hr p).target=actualLevelChartTarget (E:=E) f hf a hr p :=
  chartFromOpenHomeomorph_target _ _ _ _ _ _

theorem actualNativeRegularLevelChart_forward (p q : ActualNativeRegularLevel f a)
    (hq : q∈(actualNativeRegularLevelChart (E:=E) f hf a hr p).source) :
    actualNativeRegularLevelChart (E:=E) f hf a hr p q=
      (actualRegularLevelModelEquiv (E:=E) f p (hr p)).symm ((levelAmbient (E:=E) f hf a hr p).ambient q).2 := by
  rw [actualNativeRegularLevelChart_source] at hq
  exact chartFromOpenHomeomorph_apply
    (actualLevelChartSource (E:=E) f hf a hr p) (actualLevelChartTarget (E:=E) f hf a hr p)
    ((levelAmbient (E:=E) f hf a hr p).ambient.open_source.preimage continuous_subtype_val)
    ((levelAmbient (E:=E) f hf a hr p).ambient.open_target.preimage (actualLevelCoordinateInsert (E:=E) f a hr p).continuous)
    (actualLevelChartHomeomorph (E:=E) f hf a hr p)
    ⟨p,(levelAmbient (E:=E) f hf a hr p).memSource⟩ ⟨q,hq⟩

theorem actualNativeRegularLevelChart_inverse (p : ActualNativeRegularLevel f a) (y : Kmod)
    (hy : y∈(actualNativeRegularLevelChart (E:=E) f hf a hr p).target) :
    (((actualNativeRegularLevelChart (E:=E) f hf a hr p).symm y) : M)=
      (levelAmbient (E:=E) f hf a hr p).ambient.symm (actualLevelCoordinateInsert (E:=E) f a hr p y) := by
  rw [actualNativeRegularLevelChart_target] at hy
  exact congrArg (fun q : ActualNativeRegularLevel f a => q.val) (chartFromOpenHomeomorph_symm_apply
    (actualLevelChartSource (E:=E) f hf a hr p) (actualLevelChartTarget (E:=E) f hf a hr p)
    ((levelAmbient (E:=E) f hf a hr p).ambient.open_source.preimage continuous_subtype_val)
    ((levelAmbient (E:=E) f hf a hr p).ambient.open_target.preimage (actualLevelCoordinateInsert (E:=E) f a hr p).continuous)
    (actualLevelChartHomeomorph (E:=E) f hf a hr p)
    ⟨p,(levelAmbient (E:=E) f hf a hr p).memSource⟩ ⟨y,hy⟩)

theorem actualNativeRegularLevelChart_mem (p : ActualNativeRegularLevel f a) :
    p∈(actualNativeRegularLevelChart (E:=E) f hf a hr p).source := by
  rw [actualNativeRegularLevelChart_source]
  exact (levelAmbient (E:=E) f hf a hr p).memSource

@[reducible] def actualNativeRegularLevelChartedSpace :
    ChartedSpace Kmod (ActualNativeRegularLevel f a) where
  atlas := range (actualNativeRegularLevelChart (E:=E) f hf a hr)
  chartAt := actualNativeRegularLevelChart (E:=E) f hf a hr
  mem_chart_source := actualNativeRegularLevelChart_mem (E:=E) f hf a hr
  chart_mem_atlas p := mem_range_self p

#print axioms actualRegularLevelModelEquiv
#print axioms actualRegularLevelProjection
#print axioms actualLevelChartHomeomorph
#print axioms actualNativeRegularLevelChart_forward
#print axioms actualNativeRegularLevelChart_inverse
#print axioms actualNativeRegularLevelChartedSpace
end CannasHarness.Smooth.Ch30BookCircle
